# hemoterm specification

hemoterm is a terminal interface and a small coding agent, written in Blood. It has four tools (`read`, `write`, `edit`, `bash`), branching sessions with exact undo, and extensions that run in a WebAssembly sandbox. This specification turns the [PRD](PRD.md) into interfaces, invariants and tests for v0.1.

## Summary

- The core has no access to the machine. It declares five services: `LlmStream`, `ToolExec`, `SessionLog`, `Approval` and `Render`. The same core runs in a terminal, in CI and in a browser.
- The renderer sends only what changed. Its output is specified to the byte, modelled in Lean, and to be proved correct even for terminals that disagree about wide characters.
- An edit is a linear value. It is shown, approved, logged with its inverse and then written atomically. The compiler rejects code that skips a step or forgets the value.
- A session is an append-only file. Forking and navigating never change earlier lines.
- Extensions declare what they may use. Their workspace writes become ordinary patches with approval and undo.
- A scenario and a seed determine a run, on every target.
- `bash` is not sandboxed. Approval is its only control.

Status on 2026-12-30: specification only. The riskiest decisions were tried in small programs, whose results and limits are in the [evidence](docs/spec/evidence/README.md).

## Sections

| Section | Content |
|---|---|
| [00 Overview](docs/spec/00-overview.md) | Goals, milestones, deviations from the PRD, risks |
| [01 Architecture](docs/spec/01-architecture.md) | Packages, one turn step by step, ownership, dependencies |
| [02 Public API](docs/spec/02-public-api.md) | Surfaces, contracts of the five services |
| [03 Data model](docs/spec/03-data-model.md) | Supporting types, invariants, formats, limits |
| [04 Error model](docs/spec/04-error-model.md) | Classes, codes, recovery |
| [05 Observability](docs/spec/05-observability.md) | Diagnostic log, counters, redaction |
| [06 Security](docs/spec/06-security.md) | Trust, controls, what is not protected |
| [07 Testing strategy](docs/spec/07-testing-strategy.md) | Methods, levels, rules |
| [08 Performance budget](docs/spec/08-performance-budget.md) | Hard and soft budgets |
| [09 Release and versioning](docs/spec/09-release-and-versioning.md) | Versions, compatibility, procedure |
| [10 Glossary](docs/spec/10-glossary.md) | Terms |

## Decisions

| RFC | Decides |
|---|---|
| [0001](docs/rfcs/RFC-0001-toolchain-and-packages.md) | Compiler pin, packages, capabilities, source gates |
| [0002](docs/rfcs/RFC-0002-cell-grid-and-width.md) | Cells, wide glyphs, width table |
| [0003](docs/rfcs/RFC-0003-ansi-diff-emitter.md) | Exact output bytes |
| [0004](docs/rfcs/RFC-0004-transcript-layout-and-widgets.md) | Layout, streaming markdown, cards, pickers |
| [0005](docs/rfcs/RFC-0005-input-and-commands.md) | Input decoding, keys, slash commands |
| [0006](docs/rfcs/RFC-0006-effect-boundary-and-agent-loop.md) | Five services, `App`, turn loop |
| [0007](docs/rfcs/RFC-0007-linear-patches-and-commit.md) | Patches, commit protocol, recovery, undo |
| [0008](docs/rfcs/RFC-0008-session-tree-and-log.md) | Log format, tree, chain, signing |
| [0009](docs/rfcs/RFC-0009-built-in-tools.md) | Four tools, paths, stale files, processes |
| [0010](docs/rfcs/RFC-0010-approval-policy.md) | Approval modes, policy file |
| [0011](docs/rfcs/RFC-0011-model-providers.md) | Remote, local and scripted models |
| [0012](docs/rfcs/RFC-0012-sandboxed-extensions.md) | Extension manifest, guest contract, reload |
| [0013](docs/rfcs/RFC-0013-deterministic-replay.md) | Scenarios, seeds, faults, traces |
| [0014](docs/rfcs/RFC-0014-lean-specification.md) | Model, theorems, golden files |
| [0015](docs/rfcs/RFC-0015-parity-and-change-isolation.md) | Comparison, refused programs, mutants, isolation |
| [0016](docs/rfcs/RFC-0016-cli-and-native-host.md) | Commands, configuration, terminal handling |
| [0017](docs/rfcs/RFC-0017-browser-playground-and-site.md) | Browser module, page, links |
| [0018](docs/rfcs/RFC-0018-benchmarks.md) | Workloads, metrics, gates |
| [0019](docs/rfcs/RFC-0019-ci-and-release.md) | CI jobs, release |

## Open questions

| ID | Question | Owner | Resolve in |
|---|---|---|---|
| OQ-1 | License | AbdelStark | Before the first tag ([RFC-0001](docs/rfcs/RFC-0001-toolchain-and-packages.md#open-questions)) |
| OQ-2 | Which glyphs all terminals advance equally | AbdelStark | M2, terminal survey ([RFC-0003](docs/rfcs/RFC-0003-ansi-diff-emitter.md#open-questions)) |
| OQ-3 | `sanguine` release with deterministic sealing | AbdelStark | M3, signing ([RFC-0008](docs/rfcs/RFC-0008-session-tree-and-log.md#open-questions)) |
| OQ-4 | Tool schemas in `bloodtorch` chat formats | AbdelStark | M4, local provider ([RFC-0011](docs/rfcs/RFC-0011-model-providers.md#open-questions)) |
| OQ-5 | Interruptible calls in `hematome` | AbdelStark | M4, engine integration ([RFC-0012](docs/rfcs/RFC-0012-sandboxed-extensions.md#open-questions)) |

## Reading order

New contributors: 00, 01, then the RFC of the subsystem. Implementers of any part that writes files or bytes: also RFC-0014 and RFC-0015. The work is tracked in [docs/roadmap/IMPLEMENTATION.md](docs/roadmap/IMPLEMENTATION.md).

If two documents disagree, an RFC wins over a section, and the Lean model wins over an RFC for emitted bytes, patches and tree operations. The disagreement is a bug to be filed.
