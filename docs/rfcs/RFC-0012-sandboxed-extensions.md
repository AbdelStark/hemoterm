# RFC-0012: Sandboxed extensions

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M4

## Summary

An extension is a directory with a JSON manifest and a WebAssembly module. The manifest declares its tools and embeds a `hematome` capability manifest. The module runs inside `hematome`, exchanges JSON through an in-memory mailbox mount, and never writes to the workspace directly: its writes are staged and become ordinary patches. A reload swaps the module only if everything validates, and asks again if the authority grew.

## Motivation

FR5 requires extensions to run in `hematome` with explicit manifests for `Net`, `Fs`, `Clock`, `Secret` and `Fuel`, so that code written by an agent cannot reach undeclared resources. PRD section 1 also asks for hot reload. FR3 and FR4 demand that aborted or undone changes leave exact contents, which direct guest writes would break.

## Goals

- Reading one file shows everything an extension may do.
- A guest that calls an undeclared capability does not start.
- Extension edits have the same approval, crash safety and undo as built-in edits.

## Non-Goals

- Extensions that change the interface, intercept events or replace built-in tools.
- State kept in guest memory between calls.
- Installing extensions from a registry.

## Proposed Design

### Manifest, `hemoterm.extension/1`

```json
{
  "schema": "hemoterm.extension/1",
  "name": "fmt",
  "version": "0.1.0",
  "module": "fmt.wasm",
  "tools": [{"name": "format", "description": "Formats one file.",
             "input_schema": {"type": "object", "properties": {"path": {"type": "string"}}, "required": ["path"]}}],
  "sandbox": {
    "schema": "hematome.manifest/1",
    "limits": {"fuel": 50000000},
    "fs": {"mounts": [{"guest": "/work", "source": "workspace", "write": true}]}
  }
}
```

`name` and tool names match `[a-z][a-z0-9_]{0,31}`. The model sees a tool as `ext_<extension>_<tool>`, so no extension can shadow a built-in. `module` is a file name without separators. Unknown fields are errors. Tools are declared here and not queried from the guest, so loading runs no guest code.

`sandbox` is passed to `hematome` after these additions and checks:

- A mount `{"guest": "/call", "source": "hemoterm-call", "write": true}` is added. Declaring `/call` or that source is an error.
- `source` may only be `workspace` or `workspace:<relative directory>`.
- `limits.fuel` defaults to 50,000,000 and may not exceed it without the user's `--ext-fuel`.
- A `secret` grant names an entry of the user's `ext_secrets` configuration. An unknown name fails the load.

### Host interface

```blood
namespace hemoterm.agent
/// Implemented by `ext`. `ExtHost.None` has no tools and refuses every operation.
pub service ExtHost {
    fn tools() -> Vec<ToolSpec>
    fn call(tool: str, args_json: str) -> ExtReply fails { ToolError }
    fn admin(op: hemoterm.tui.ExtOp) -> str fails { ToolError }
}
```

The core knows only this service, so it builds without `hematome`.

### Guest contract

The module exports `ht_invoke(tool: i32) -> i32`, where `tool` is the index in `tools`. Before the call, `/call/in.json` holds the arguments, already valid JSON. The guest writes its result text to `/call/out.txt` and returns 0. Any other value marks the result as an error. The file is limited to 256 KiB. Each call runs in a fresh instance, as `hematome` specifies.

This uses `hematome`'s existing `fs_read` and `fs_write` imports and adds no import of its own.

### Workspace writes

`ext/` implements `hematome.cap.FsStore` with three parts: the mailbox in memory, the workspace read through `tx.Store`, and an overlay that holds everything the guest writes. Reads see the overlay first. The disk is not touched during the call.

After a normal return, each changed file becomes a `Patch` in `ExtReply.changes`, in path order, with `pre` taken from the content at the guest's first access. The App stages them one after the other. Each one goes through approval, logging and commit like a built-in edit. If the guest traps, runs out of fuel or returns non-zero, the overlay is dropped. At most 64 files and 16 MiB may change per call.

### Lifecycle

| Action | Steps |
|---|---|
| Load | Read manifest and module; validate both; `hematome.sandbox.load`; approve; record `ext` with both digests; add tools |
| Reload | Same as load on the new files. Equal or smaller authority swaps without a question. Larger authority asks. Any failure keeps the old version active |
| Unload | Remove tools; record `ext` |

Authority is compared on the parsed manifest: every network rule, mount, secret, clock mode and limit of the new one must be equal to or contained in one of the old. If containment is not obvious, it counts as larger. A changed module with unchanged authority does not ask, because the sandbox bounds it equally.

Extensions change only between turns. A changed tool list drops earlier reasoning parts from later requests ([RFC-0011](RFC-0011-model-providers.md#append-only-requests)), so the confirmation of a load says this when the session has any. Calls recorded in the log name the module digest.

### Status

After each call the status bar shows the fuel left. The tool card names the trap or the denied capability, without the guest's data.

### Failure modes

| Failure | Response |
|---|---|
| Import without grant | Load fails with `hematome`'s `NotGranted`; no instruction runs |
| Denied request at run time | Trap; the call fails; the overlay is dropped |
| Fuel exhausted | Same |
| Result is not UTF-8 or too large | The call fails |
| The workspace changed during approval | `Conflict` for that file, as for any patch |

## Alternatives Considered

- **Custom host imports for tool input and output.** More direct. Rejected: `hematome`'s import module is closed and versioned, and the mailbox needs no change there.
- **Direct writes through a workspace mount.** Simple. Rejected: `hematome` states that guest writes are not atomic, so a trap would leave partial changes with no undo.
- **Reload automatically when a file changes.** Rejected: a half-written build would load in the middle of a turn.
- **The guest describes its own tools.** Rejected: names and schemas would come from code that nobody approved yet.
- **Native plugins.** Out of scope in the PRD.

## Drawbacks

- A call blocks the interface until it ends. With the default fuel limit this should be well under a second, but it is unmeasured because `hematome` has no code yet. Network waits come on top.
- Guests need file access just to receive arguments.
- Interpreted code is slow for heavy work.

## Migration / Rollout

The manifest parser, overlay and lifecycle are built and tested against a stub engine. The real engine is connected when `hematome` publishes a release. M4 closes only with the real engine.

## Testing Strategy

- Manifest table of at least 40 invalid files, including a mailbox override, `../` in a source, name collisions and unknown fields.
- One guest per capability that calls it without a grant: load fails. With a grant but outside its rules: trap, and no patch.
- A guest that writes two files and then traps: the workspace is unchanged, byte for byte.
- A guest that writes one file: one approval, and `/undo` restores the bytes.
- Authority comparison: 30 pairs of manifests with expected result; property: every manifest is contained in itself, and adding any grant makes it larger.
- Reload with an invalid module keeps the previous tools working.

## Open Questions

- **OPEN QUESTION OQ-5 (owner: AbdelStark, resolve in the M4 engine integration issue):** can `hematome` expose stepwise execution in its embedding API, so that long calls can be interrupted? If not, the fuel limit stays the only bound.

## References

- FR5, PRD section 2 (`ToolExec`), M4.
- `hematome` RFC-0005 (guest ABI), RFC-0006 (manifest), RFC-0007 (filesystem), RFC-0014 (embedding API).
