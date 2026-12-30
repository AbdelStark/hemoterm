# Status

As of 2026-12-30. If this page and the [issues](https://github.com/AbdelStark/hemoterm/issues) differ, the issues are right.

## Exists today

| Part | State |
|---|---|
| Specification | Overview, architecture, security and 19 design records |
| Workspace | Builds with Blood 0.0.28. The packages are empty |
| Checks | Source rules, and programs that the compiler must refuse |
| Lean model | Widths, styles, cells and grids, terminal operations and their bytes, a terminal, the renderer |
| Proofs | Putting text and filling keep a grid well formed. Decoding the bytes of an operation gives the operation back. The rows that the renderer paints equal the next grid |
| Prototypes | The renderer, service wiring, refused programs and terminal exit |

## Specified, not built

| Part | Design |
|---|---|
| The rest of the rendering theorem (erasing, scrolling, frames), and the theorems about undo and the session tree | [RFC-0014](../../docs/rfcs/RFC-0014-lean-specification.md) |
| The interface: renderer, transcript, input | [RFC-0003](../../docs/rfcs/RFC-0003-ansi-diff-emitter.md) to [RFC-0005](../../docs/rfcs/RFC-0005-input-and-commands.md) |
| Edits, undo and sessions | [RFC-0007](../../docs/rfcs/RFC-0007-linear-patches-and-commit.md), [RFC-0008](../../docs/rfcs/RFC-0008-session-tree-and-log.md) |
| The four tools and approval | [RFC-0009](../../docs/rfcs/RFC-0009-built-in-tools.md), [RFC-0010](../../docs/rfcs/RFC-0010-approval-policy.md) |
| Model providers | [RFC-0011](../../docs/rfcs/RFC-0011-model-providers.md) |
| Extensions in a sandbox | [RFC-0012](../../docs/rfcs/RFC-0012-sandboxed-extensions.md) |
| The command line | [RFC-0016](../../docs/rfcs/RFC-0016-cli-and-native-host.md) |

No speed is claimed until the benchmarks of [RFC-0018](../../docs/rfcs/RFC-0018-benchmarks.md) exist.

hemoterm is under the [Apache License 2.0](../../LICENSE). [NOTICE](../../NOTICE) lists the third-party material.

The [implementation tracker](../../docs/roadmap/IMPLEMENTATION.md) lists the work items in order.
