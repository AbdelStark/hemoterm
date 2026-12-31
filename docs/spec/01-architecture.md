# 01 Architecture

## Layers

```
   cli        web            entry points
    |          |
   host       (scripted)     service implementations with real authority / none
    |          |
    +---- ext, local, sign   integrations, each in its own package
    |          |
    +----------+
         |
       agent                 turn loop, tools, providers' parsers, policy
      /  |   \
   tui session  tx           rendering, history, edits
```

Arrows of dependency point down. `agent`, `tui`, `session` and `tx` form the *core*: pure Blood, `caps: []`, no `ffi`. `ext`, `local` and `sign` also have no capabilities, but depend on sibling projects. Only `host` and `cli` can reach the operating system. `web` exports functions for the browser and has no capabilities.

`spec/` holds the Lean model, `parity/` the comparison tools, `bench/` the measurements and `site/` the static pages. The package table with capabilities is in [RFC-0001](../rfcs/RFC-0001-toolchain-and-packages.md).

## Subsystems

| Subsystem | Responsibility | RFCs |
|---|---|---|
| `tui` | Cells, widths, emitter, layout, markdown, pickers, input decoding | 0002, 0003, 0004, 0005 |
| `tx` | Patches, line diff, commit protocol, paths, command handles | 0007, 0009 |
| `session` | Log records, hash chain, tree, recovery, signing hook | 0008 |
| `agent` | `App`, five services, tools, approval, providers, commands | 0006, 0009, 0010, 0011 |
| `ext` | Extension manifests, overlay, lifecycle | 0012 |
| `local`, `sign` | Local model, checkpoint signatures | 0011, 0008 |
| `host`, `cli` | Terminal, files, processes, HTTP, commands, configuration | 0016 |
| `web`, `site` | Browser module, worker, page, documentation | 0017 |
| `spec` | Model, proofs, golden files | 0014 |
| `parity` | Comparison, refused programs, mutants, `bloodline` adapter | 0013, 0015 |
| `bench` | Workloads, metrics, budgets | 0018 |

## One turn

1. `host` reads bytes from the terminal. `tui.Decoder` turns them into inputs. `App.step` puts text into the editor. Enter submits.
2. `App` appends a `user` record and opens a model stream through `LlmStream`.
3. On each step it takes ready stream events, updates the transcript, draws the view into a new grid, and passes the emitter's bytes to `Render`.
4. The model ends its reply with an `edit` call. `App` records it and calls `ToolExec.stage`, which returns a linear `PendingPatch`. Nothing is written yet.
5. `Approval.decide` returns `Ask`. The diff is shown. The user presses `y`.
6. `session.log_intent` writes the patch with its inverse, syncs, and returns a `LoggedPatch`. `ToolExec.commit` replaces the file. `commit` and `tool_result` records follow.
7. `App` opens the next stream with the result. A reply without tool calls ends the turn.

In a denial, step 6 is replaced by `PendingPatch.discard` and a result that states the denial. There is no other way to get rid of the value.

## State and ownership

| State | Owner | Survives a crash |
|---|---|---|
| Conversation, tree, undo records | Session log | Yes, up to the last sync |
| Files | Workspace | Yes; each is old or new, never mixed |
| Phase, pending patch, running command | `App` (linear) | No; recovery closes them |
| Shown grid, style tables | `Renderer` | No; the next frame repaints |
| Extension code and grants | `ToolExec` layer | No; reloaded from command-line options |

There are no global variables. The browser module keeps its sessions in the standard library's box store because exports are plain functions ([RFC-0017](../rfcs/RFC-0017-browser-playground-and-site.md#module)).

## Concurrency

The core is single-threaded and driven by events. In `host`, each HTTP stream has one worker task, and child output is read by polling. They pass data through bounded channels and wake the main loop. Only the main loop calls `App.step`. In the browser, the module runs in one worker without threads.

At most one model stream and one child process exist at a time. Tool calls run one after the other in the order the model gave them.

## Determinism

The core reads no clock and no random source. Time arrives with each step; pseudo-random choices come from the run seed. For the same events and service replies, all frame bytes and log bytes are equal on every target ([INV-REPLAY](../rfcs/RFC-0013-deterministic-replay.md#invariant)).

## External dependencies

| Dependency | Version | Used by | Why this constraint |
|---|---|---|---|
| Blood | 0.0.28 exactly | everything | Pre-alpha; language and codes change between releases |
| `md`, `fuzzy`, `http`, `http.tls`, `tls`, `vt`, `verify` | With the compiler | `tui`, `host`, tests | Shipped and versioned together |
| Lean | 4.37.0 exactly | `spec` | Proofs and core lemmas change between releases |
| `hematome` | First release with `Program.invoke`, then an exact commit | `ext` | No release yet |
| `bloodline`, `bloodtorch`, `sanguine` | Same rule | `parity/bloodline`, `local`, `sign` | No release yet |
| Unicode | 18.0.0 | `spec/data`, `tui` | Version in the pinned standard library |
| Node.js | 24 LTS | CI scripts, wasm tests | Current long-term release; no npm packages in scripts |
| `@xterm/xterm` | One exact version, chosen in its issue, vendored with hash | `site` | Behaviour of the demo must not change by itself |
| `bash` | 3.2 or later | `bash` tool | Version shipped with macOS |
| Clang and `wasm-ld` | As required by the pinned compiler | builds | Linking |
