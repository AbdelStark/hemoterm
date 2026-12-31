# RFC-0001: Toolchain, packages and capability boundaries

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M1

## Summary

hemoterm targets the Blood compiler published at `github.com/anomalyco/blood`, pinned to 0.0.28, and Lean 4.37.0. The PRD's effects become Blood services. The repository is one workspace whose core packages declare `caps: []`, so the compiler refuses host access from them. Each sibling project (`hematome`, `bloodline`, `bloodtorch`, `sanguine`) is confined to one package, so the core builds without it.

## Motivation

PRD FR2 requires exact effects in signatures and no ambient access. FR6 requires a core without `std.Unsafe` or C bindings. The PRD writes effects as rows, `/ {LlmStream, ToolExec, ...}`. Blood 0.0.28 has no row syntax and no resumable handlers. It has `service` declarations, `layer` implementations, `needs { .. }` and `fails { .. }` clauses, and per-package capability lists.

The four sibling projects had specifications but no code on 2026-12-30. A design that imports them from the core would block every milestone on them.

## Goals

- One table maps each PRD notation to a construct that compiles.
- A host call from a core package fails `blood check`.
- `spec`, `tui`, `tx`, `session` and `agent` build and pass their tests with no sibling project present.

## Non-Goals

- Supporting several compiler versions, or another language named Blood.
- Windows. The compiler marks it experimental.

## Proposed Design

### Notation

| PRD | Blood |
|---|---|
| Effect `Render` | `pub service Render { .. }` |
| `/ {Render, SessionLog}` | `needs { Render, SessionLog }` |
| Pure function | No `needs` clause |
| Effect handler | `layer`, installed by `provide { .. }` |
| Linear value | `linear struct`; dropping one is `linear_not_consumed` |
| Error effect | `fails { E }` |

### Packages

| Directory | Package | `caps` | Depends on | PRD module |
|---|---|---|---|---|
| `tui/` | `hemoterm.tui` | `[]` | `md`, `fuzzy` | tui |
| `tx/` | `hemoterm.tx` | `[]` | none | tx |
| `session/` | `hemoterm.session` | `[]` | `tx` | session |
| `agent/` | `hemoterm.agent` | `[]` | `tui`, `tx`, `session` | agent |
| `ext/` | `hemoterm.ext` | `[]` | `agent`, `tx`, `hematome` | agent (extension host) |
| `local/` | `hemoterm.local` | `[]` | `agent`, `bloodtorch` | agent (local provider) |
| `sign/` | `hemoterm.sign` | `[]` | `session`, `sanguine` | session (signing hook) |
| `host/` | `hemoterm.host` | `[.Fs, .Process, .Tty, .Stdio, .Env, .Clock, .Net, .Random, .Scheduler]`, `ffi` symbol `getpid` | core, `http`, `http.tls`, `tls` | cli |
| `cli/` | `hemoterm.cli` | same `caps` as `host`, no `ffi` | all above, `host` with `allow_ffi` | cli |
| `web/` | `hemoterm.web` | `[]`, `ffi` symbols `ht_*` | core, `ext` | site |
| `parity/` | `hemoterm.parity` | `[.Fs, .Stdio]` | core; `bloodline` in one member | spec tooling |
| `bench/` | `hemoterm.bench` | `[.Fs, .Stdio, .Env]` | core | bench |

`spec/` (Lean) and `site/` (static files) are not Blood packages. Dependencies point downward in this table only. "Core" means `tui`, `tx`, `session` and `agent`.

`md` and `fuzzy` are first-party packages of the compiler distribution with `caps: []` and no `ffi`. They are the only dependencies of the core. `vt`, `verify` and `ui.tokens` are test dependencies.

### No C code

The PRD allows thin PTY and termios shims in the CLI adapter. None have to be written. `std.sys.Tty` provides raw mode and window size, `std.sys.spawn_io` provides grouped child processes with pipes, and `http.HttpStream` provides streaming HTTP, all behind ordinary capabilities. Two packages declare `ffi`, because the compiler asks for a symbol list. `web/` lists its `@export` names. `host/` lists `getpid`, the marker symbol of the standard library's `std.os.ExitCleanup` service, which restores the terminal after a trap or a fatal signal ([RFC-0016](RFC-0016-cli-and-native-host.md#terminal-setup)). No package declares an `extern service` of its own, and no C source is linked.

### Source gates

Two holes remain in `caps`: a function may declare `needs { std.sys.Fs }` and receive it from a caller, and tests get wider grants. `parity/gates.mjs` therefore rejects, in non-test files of `caps: []` packages:

| Gate | Rejects |
|---|---|
| G-UNSAFE | `std.Unsafe`, `extern service`, `@c_fn`; `@export` outside `web/` |
| G-AMBIENT | `std.sys.`, `std.os.`, `std.perf.`, `std.tasks.`, `dbg(` |
| G-CAPS | a manifest whose `caps` or `ffi` differs from the table above |
| G-VIS | an item with neither `pub` nor `priv` |
| G-MAP | iteration over `Map` or `Set` where order could reach output |

### Pins

| Tool | Version | Reason |
|---|---|---|
| Blood | exactly 0.0.28, in `workspace.blood` | Ten releases appeared between 2026-12-22 and 2026-12-30 with no compatibility promise |
| Lean | `leanprover/lean4:v4.37.0` | The feasibility proofs were checked with it |
| Clang and `wasm-ld` | one LLVM major with the wasm32 backend | Needed to link `web/`; Apple's Clang lacks the backend |
| Node.js | 24.x | Runs the wasm module and gate scripts |

A pin moves in its own pull request that runs every gate. Sibling projects compile with this workspace's compiler, so their pins must accept 0.0.28; `hematome` states 0.0.27 today, which the first integration issue must reconcile.

### Failure modes

| Failure | Response |
|---|---|
| A sibling project has no usable release | Its package stays out of `workspace.blood`; milestones that name it stay open; core work continues |
| A compiler upgrade changes output bytes | Treated as a possible miscompilation until explained |
| A first-party package gains `ffi` | G-CAPS on the lockfile fails; stay on the pin |

## Alternatives Considered

- **Build on the first-party `tui` and `terminal` packages.** They are mature and would save weeks. Rejected: `terminal` declares FFI symbols, which FR6 forbids in the core, and FR8 needs a renderer small enough to be modelled byte for byte in Lean.
- **Use the first-party `diff` package.** Its manifest declares `ffi`, so FR6 excludes it. The line diff in `tx` is about 150 lines.
- **Eight packages, exactly as in PRD section 4.** Rejected: `agent` would then depend on `hematome` and `bloodtorch`, and `cli` would mix host access with orchestration.
- **Track the newest compiler.** Rejected: unrelated breakage would land in arbitrary pull requests.

## Drawbacks

- Twelve packages for a small program.
- Readers must translate PRD notation.

## Migration / Rollout

The first pull request creates `workspace.blood` with empty packages, so the gates run from the start.

## Testing Strategy

- One compile-refusal case per capability: a core function that provides `std.sys.SystemStdio` and one that provides `std.Unsafe` fail with `service_wiring`.
- One fixture per source gate that must be rejected.
- CI builds the core with `ext`, `local` and `sign` removed from the workspace.

## Open Questions

None. OQ-1 is resolved: the license is Apache-2.0, decided by the repository owner on 2026-12-30. See [section 09](../spec/09-release-and-versioning.md#license).

## References

- PRD sections 1, 3 (FR2, FR6) and 4.
- [Feasibility evidence](../spec/evidence/README.md).
