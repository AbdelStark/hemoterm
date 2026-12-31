# 03 Data model

RFCs define the central types where they are used. This section defines the supporting types, lists every named invariant and every versioned format, and fixes limits. All blocks here and in the RFCs were type-checked together against the pinned compiler with stub bodies ([evidence](evidence/README.md)).

## Where types live

| Namespace | Types | Defined in |
|---|---|---|
| `hemoterm.tui` | `Cell`, `Style`, `Grid`, `Tables`, `Size` | [RFC-0002](../rfcs/RFC-0002-cell-grid-and-width.md) |
| `hemoterm.tui` | `Renderer`, `Cursor`, `Scroll`, `TermCaps` | [RFC-0003](../rfcs/RFC-0003-ansi-diff-emitter.md) |
| `hemoterm.tui` | `View`, `Block`, `ToolCard`, `Status` | [RFC-0004](../rfcs/RFC-0004-transcript-layout-and-widgets.md) |
| `hemoterm.tui` | `Key`, `Input`, `Decoder`, `Command` | [RFC-0005](../rfcs/RFC-0005-input-and-commands.md) |
| `hemoterm.tx` | `Patch`, `PendingPatch`, `Receipt`, `Store` | [RFC-0007](../rfcs/RFC-0007-linear-patches-and-commit.md) |
| `hemoterm.tx` | `RelPath`, `ChildHandle`, `Proc` | [RFC-0009](../rfcs/RFC-0009-built-in-tools.md) |
| `hemoterm.session` | `Record`, `Tree`, `SessionLog`, `LoggedPatch` | [RFC-0008](../rfcs/RFC-0008-session-tree-and-log.md), RFC-0007 |
| `hemoterm.agent` | `App`, `Event`, `LlmStream`, `ToolExec`, `Approval`, `Render` | [RFC-0006](../rfcs/RFC-0006-effect-boundary-and-agent-loop.md) |
| `hemoterm.agent` | `ModelRequest`, `StreamEvent`, `Part` | [RFC-0011](../rfcs/RFC-0011-model-providers.md) |

## Supporting types

```blood
namespace hemoterm.tui
@derive(Copy, Eq, Show) pub enum Level { Info, Warn, Error }
@derive(Copy, Eq, Show) pub enum LineSign { Context, Add, Remove, Gap }
pub struct DiffLine { pub sign: LineSign, pub old_no: u32, pub new_no: u32, pub text: str }
@derive(Copy, Eq, Show) pub enum ScrollPos { Tail, At { block: u64, line: u64 } }
pub struct Editor { pub text: str, pub at: u64, pub history: Vec<str> }
pub struct Picker { pub query: str, pub items: Vec<str>, pub ranked: Vec<u64>, pub selected: u64 }
pub struct ApprovePanel { pub title: str, pub lines: Vec<DiffLine>, pub scroll: u64, pub shown_at_ms: u64 }
pub struct LineCache { priv entries: Vec<CachedBlock> }
pub struct CachedBlock { priv block: u64, priv width: u16, priv rev: u64, priv lines: Vec<str> }
pub enum ExtOp { Load { dir: str }, Reload { name: str }, Unload { name: str }, List }
@derive(Eq, Show) pub enum CommandError { Unknown { name: str }, MissingArgument, BadNumber }
```

```blood
namespace hemoterm.tx
@derive(Copy, Eq, Show) pub enum PathError { Empty, TooLong, Syntax, Traversal, Outside, GitDir }
@derive(Copy, Eq, Show) pub enum PatchError { BaseMismatch, NoMatch { near: bool }, Ambiguous { count: u64 }, NoChange, Binary, TooLarge }
@derive(Copy, Eq, Show) pub enum StoreError { NotFound, Denied, Symlink, Outside, IsDir, Full, Crashed, Io { code: i32 } }
@derive(Copy, Eq, Show) pub enum CommitError { Conflict, Store { error: StoreError }, Unknown }
@derive(Copy, Eq, Show) pub enum ProcError { NoShell, Denied, Io { code: i32 } }
pub struct FileImage { pub bytes: Vec<u8>, pub mode: u32 }
pub struct TempName { priv text: str }
```

```blood
namespace hemoterm.session
@derive(Copy, Eq, Show) pub enum LogError { ReadOnly, Full, Crashed, Io { code: i32 } }
@derive(Copy, Eq, Show) pub enum LoadError { Schema, Empty }
@derive(Copy, Eq, Show) pub enum SignError { Key, Scheme }
@derive(Copy, Eq, Show) pub enum LoadState { Clean, TornTail { at: u64 }, ReadOnly { line: u64 } }
pub struct Loaded { pub tree: Tree, pub state: LoadState }
pub struct NodeMeta { priv parent: Option<u64>, priv offset: u64, priv is_node: bool }
pub struct BranchName { priv node: u64, priv name: str }
pub enum Body {
    Session { schema: str, workspace: str, prompt: str, build: str }
    User { text: str }
    Assistant { json: str, epoch: [u8; 32], interrupted: bool }
    ToolCall { call: str, tool: str, args_json: str }
    Approval { call: str, approved: bool, source: str }
    Intent { call: str, patch: hemoterm.tx.Patch, reverts: Option<u64> }
    Commit { intent: u64, post: hemoterm.tx.FileState, recovered: bool }
    Abort { intent: u64, reason: str }
    ToolResult { call: str, text: str, is_error: bool, dropped: u64 }
    Head { to: u64 }
    Fork { at: u64, name: str }
    Ext { name: str, action: str, manifest: [u8; 32], module: [u8; 32] }
    Checkpoint { chain: [u8; 32], scheme: str, key: [u8; 32], signature: Vec<u8> }
}
```

```blood
namespace hemoterm.agent
@derive(Copy, Eq, Show) pub enum Role { User, Assistant }
pub struct ModelRef { pub provider: str, pub model: str }
pub struct ToolSpec { pub name: str, pub description: str, pub input_schema: str }
pub struct ReadArgs { pub path: hemoterm.tx.RelPath, pub offset: u64, pub limit: u64 }
pub struct BashArgs { pub command: str, pub timeout_ms: u32 }
pub enum ChangeArgs {
    Write { path: hemoterm.tx.RelPath, content: str }
    Edit { path: hemoterm.tx.RelPath, old: str, new: str, all: bool }
    /// An inverse for `/undo`, or an extension's change.
    Exact { patch: hemoterm.tx.Patch }
}
pub struct ToolText { pub text: str, pub dropped: u64, pub state: hemoterm.tx.FileState }
pub struct FileList { pub paths: Vec<str>, pub truncated: bool }
pub struct ExtReply { pub text: str, pub is_error: bool, pub fuel_left: u64, pub changes: Vec<hemoterm.tx.Patch> }
@derive(Copy, Eq, Show) pub enum ToolError {
    Path { error: hemoterm.tx.PathError }
    Patch { error: hemoterm.tx.PatchError }
    Store { error: hemoterm.tx.StoreError }
    Proc { error: hemoterm.tx.ProcError }
    Stale, Unread, BadArguments, UnknownTool
    Extension { code: u16 }
}
pub struct ModelInfo { pub model: ModelRef, pub max_output: u32 }
/// The first model is used until `/model` chooses another.
pub struct AppConfig { pub models: Vec<ModelInfo>, pub mode: str, pub max_rounds: u32, pub system_append: str, pub seed: u64, pub size: hemoterm.tui.Size, pub caps: hemoterm.tui.TermCaps }
```

`ExtReply.changes` holds plain patches, because a list of linear values is awkward to return. The App turns each into a `PendingPatch` when it is about to ask for approval, so INV-HOLD still covers the only moment at which one is pending.

## Invariants

| ID | Statement, short | Defined in | Checked by |
|---|---|---|---|
| INV-GRID | Leads and tails are paired | RFC-0002 | Property test; Lean `WF` |
| INV-SAFE | No control characters in cells | RFC-0002 | Property test |
| INV-MD | Streamed markdown ends as one-shot output | RFC-0004 | Property test |
| INV-KEY | No action needs a reserved browser chord | RFC-0005 | Unit test |
| INV-PAIR | Each tool call has exactly one result | RFC-0006 | Property test |
| INV-HOLD | Linear values exist only in `Deciding` and `Running` | RFC-0006 | Compiler, layer counters |
| INV-FIVE | The core needs at most five services | RFC-0006 | Compiler, source gate |
| INV-BOUND | Queues are bounded | RFC-0006 | Stress test |
| INV-PREFIX | Opaque parts are sent only behind an unchanged prefix | RFC-0011 | Property test |
| INV-APPEND | Complete log lines never change | RFC-0008 | Property test |
| INV-PARENT | A parent precedes its child | RFC-0008 | Loader; Lean `WF` |
| INV-CHAIN | The hash chain verifies | RFC-0008 | Loader |
| INV-PATH | Appending keeps existing paths | RFC-0008 | Lean T3 |
| INV-REPLAY | Same scenario and seed, same bytes | RFC-0013 | Cross-target test |
| INV-WEB | The module has no imports | RFC-0017 | CI gate |

## Versioned formats

| Format | Identifier | Defined in |
|---|---|---|
| Session log | `hemoterm.session/1` | RFC-0008 |
| Configuration | `hemoterm.config/1` | RFC-0016 |
| Policy | `hemoterm.policy/1` | RFC-0010 |
| Extension manifest | `hemoterm.extension/1` | RFC-0012 |
| Scenario | `hemoterm.scenario/1` | RFC-0013 |
| Trace | `hemoterm.trace/1` | RFC-0013 |
| Headless events | `hemoterm.events/1` | RFC-0016 |
| Benchmark result | `hemoterm.bench/1` | RFC-0018 |
| Module ABI | `ht_abi() == 1` | RFC-0017 |
| Lean model | `spec/VERSION` | RFC-0014 |

Readers reject unknown versions. Formats that people write (configuration, policy, extension, scenario) also reject unknown fields. Formats that programs write (events, benchmark results) may gain fields within a version. Compatibility rules are in [09-release-and-versioning](09-release-and-versioning.md#versioned-surfaces).

## Limits

| Limit | Value | On excess |
|---|---|---|
| Grid | 512 rows, 1,024 columns | Clamped |
| Cluster | 32 bytes, 8 scalars | U+FFFD |
| Styles, clusters per renderer | 4,096 and 65,536 | Tables rebuilt, full repaint |
| File size for tools | 8 MiB | `TooLarge` |
| `read` result, `bash` result | 256 KiB, 64 KiB | Cut, with a count |
| `bash` time | 120 s default, 600 s maximum | Stopped |
| Paste | 1 MiB | Cut, with a notice |
| Model rounds per turn | 50 | Turn ends |
| Stream event, response | 1 MiB, 16 MiB | `Protocol` |
| Files in the picker | 50,000 | `truncated` |
| Extension result, changed files, changed bytes | 256 KiB, 64, 16 MiB | Call fails |
| Extension fuel per call | 50,000,000 | Call fails |
| Laid-out lines in cache | 20,000 | Far blocks evicted |
