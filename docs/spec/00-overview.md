# 00 Overview

## Thesis

A coding agent edits files and runs commands on someone's machine. The parts that must not go wrong are small: which bytes reach the terminal, whether an edit is applied completely or not at all, whether history is kept, and what an extension may touch. hemoterm puts these parts into types and proofs, and keeps everything else ordinary.

- *Types.* The core declares its effects, and the compiler refuses any other. A staged edit and a running command are linear values, so forgetting one does not compile.
- *Proofs.* A Lean model of the renderer, of patches and of the session tree is proved correct and then used as the test oracle for the Blood code.
- *Replay.* A run is determined by a scenario and a seed. The browser page runs the same module as CI.

It is for developers who work in a terminal and want to see and undo what an agent does, and for readers interested in how far effects, linear types and proofs carry in a real interactive program.

## Goals

| Goal | PRD |
|---|---|
| Update the terminal with minimal output and no full clears | FR1 |
| Confine the core to five declared effects | FR2, FR6 |
| Leave no partial edit and no orphaned command | FR3 |
| Keep every branch and restore exact bytes on undo | FR4 |
| Run extensions with declared authority only | FR5 |
| Prove the three core properties and test the code against the model | FR7, FR8 |
| Publish reproducible measurements and a live demo behind gates | FR9 |

## Non-goals for v0.1

- Graphical windows, image protocols, font shaping.
- Several agents at once, shared sessions.
- Native plugins.
- Isolation of `bash`. It runs with the user's rights after approval ([06-security](06-security.md#what-is-not-protected)).
- Windows as a host.
- Context compaction, search tools and web tools.

## Requirements coverage

| Requirement | Specified in | Checked by |
|---|---|---|
| FR1 | RFC-0002, RFC-0003, RFC-0004 | Theorem T1, golden bytes, two terminals, byte budget |
| FR2 | RFC-0001, RFC-0006 | Compiler, source gates |
| FR3 | RFC-0007, RFC-0009 | Refused programs, crash tests |
| FR4 | RFC-0007, RFC-0008 | Theorems T2 and T3, property tests, `bloodline` |
| FR5 | RFC-0012 | Tests per capability |
| FR6 | RFC-0001 | Compiler, source gates |
| FR7 | RFC-0014 | `lake build`, axiom audit |
| FR8 | RFC-0015 | Isolation gate, parity jobs |
| FR9 | RFC-0017, RFC-0018, RFC-0019 | CI dependencies |

## Milestones

| Milestone | Done when |
|---|---|
| M1: Lean spec and proofs | T1, T2 and T3 are proved without `sorry`; golden files are generated and stable |
| M2: Differential TUI | Markdown, diffs and pickers render; byte parity holds under random resizes, scrolls and styles on native and wasm32 |
| M3: Linear edits, undo and sessions | All refused programs are refused; `/undo`, `/tree` and `/fork` pass random sequences, exhaustive crashes and `bloodline` schedules |
| M4: Tool loop and extensions | The four tools work end to end with scripts and with a live provider; an extension loads, reloads and is stopped at an undeclared call |
| M5: Benchmarks, docs and playground | Metrics are published for both targets; the site deploys from CI with working share links |

## Deviations from the PRD

| PRD says | This specification | Reason |
|---|---|---|
| Effect rows `/ {LlmStream, ...}` | `service`, `layer` and `needs` | Blood 0.0.28 has these instead of effect rows. The compiler enforces the same property |
| The core has five effects | Five for the core; `Store`, `Proc` and `CheckpointSigner` below them | The five need implementations that can be faked and faulted separately |
| Modules `tui`, `tx`, `session`, `agent`, `cli`, `bench`, `site` | Also `ext`, `local`, `sign`, `host`, `web`, `parity` | Keeps sibling projects, capabilities and exports out of the core ([RFC-0001](../rfcs/RFC-0001-toolchain-and-packages.md)) |
| Width tables shared by `spec/` and `tui` | One table in `spec/data`, checked equal to the standard library's, which `tui` uses | One fewer copy to keep in step ([RFC-0002](../rfcs/RFC-0002-cell-grid-and-width.md)) |
| Native PTY and termios shims | Standard library terminal support, no shims | The library already provides it |
| PTY transactions for commands | Pipes and process groups | A PTY package needs C bindings, and its output is harder for models to read ([RFC-0009](../rfcs/RFC-0009-built-in-tools.md#alternatives-considered)) |
| Extensions act through capabilities, including `Fs` | Workspace writes are staged and become patches | Otherwise they could not be undone (FR4) |
| Fuzzing "against the Lean 4 terminal model" | That, and two more terminals | A shared width table hides width bugs |

## Where this specification is likely wrong

- RISK: Four sibling projects have no code. RFC-0008, RFC-0012, RFC-0011 and RFC-0013 rely on their specifications. Each integration sits in its own package and issue, and the rest of the project works without it. M4 cannot close without `hematome`, and M3's `bloodline` criterion cannot close without `bloodline`.
- RISK: The full proof of T1 is larger than the reduced one. Scrolling and the byte codec may take most of M1. M2 can start with the executable model alone.
- RISK: Real terminals may break the assumptions of the stable glyph set. The survey issue in M2 decides (OQ-2).
- RISK: The TLS code of the compiler distribution is unaudited. Provider keys pass through it. A local proxy is the documented alternative.
- RISK: The compiler is pre-alpha. The pin, one compatibility function in the refusal harness and the source gates limit the damage of an upgrade.
- RISK: Extension calls block the interface. If `hematome` is slower than assumed, the default fuel must drop.

## Success criteria for v0.1.0

1. All milestones are closed and all required CI jobs pass on the tagged commit.
2. A visitor can open a share link and get the same frame hash as the native binary.
3. A user can complete a small change in a real repository with a live provider, undo it, and find the original bytes.
