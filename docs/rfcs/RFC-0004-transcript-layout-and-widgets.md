# RFC-0004: Transcript layout and widgets

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M2

## Summary

The screen is a pure function of a view state: a scrolling transcript, an approval panel or picker when active, an input editor and a status bar. Each transcript block caches its laid-out lines. Streaming markdown re-parses only the open part of a message, and the finished message always equals a one-shot rendering.

## Motivation

PRD section 2 lists streaming markdown and code blocks, collapsible tool cards, inline unified diffs, a status bar with model, token count, branch and sandbox fuel, and fuzzy `@file` and `/command` pickers. M2 requires them to render without full-screen flicker.

## Goals

- Drawing cost per frame depends on visible rows, not on transcript length.
- `draw` has no `needs` clause.
- Every state is readable without color.

## Non-Goals

- Syntax highlighting of code blocks, images, tables wider than the screen (they are clipped), mouse selection.
- A general widget toolkit.

## Proposed Design

```blood
pub enum Block {
    User { text: str }
    Assistant { text: str, done: bool }
    Tool { card: ToolCard }
    Notice { level: Level, text: str }
}
pub struct ToolCard { pub id: u64, pub title: str, pub status: CardStatus, pub body: CardBody, pub expanded: bool }
@derive(Copy, Eq, Show) pub enum CardStatus { Waiting, Running, Ok, Failed, Denied, Interrupted }
pub enum CardBody { Text { text: str }, Diff { hunks: Vec<hemoterm.tui.DiffLine> } }

pub struct View { pub blocks: Vec<Block>, pub scroll: ScrollPos, pub editor: Editor, pub overlay: Overlay, pub status: Status }
pub enum Overlay { None, Picker { p: Picker }, Tree { t: TreePanel }, Approve { a: ApprovePanel } }
/// `depth` counts the branches between the line and `main`. `branch` is set on the first line of a branch.
pub struct TreePanel { pub lines: Vec<TreeLine>, pub selected: u64 }
pub struct TreeLine { pub node: u64, pub depth: u32, pub branch: Option<str>, pub place: TreePlace, pub text: str }
@derive(Copy, Eq, Show) pub enum TreePlace { Head, OnPath, Elsewhere }
pub struct Status { pub model: str, pub tokens_in: u64, pub tokens_out: u64, pub branch: str, pub fuel_left: Option<u64>, pub mode: str }

/// Draws the whole view and says where the cursor goes and how far the transcript scrolled.
pub fn draw(v: View, mut cache: LineCache, mut g: Grid, mut t: Tables) -> (Cursor, Option<Scroll>)
```

### Regions, bottom up

| Region | Height |
|---|---|
| Status bar | 1 |
| Editor | content height, 1 to 8 rows |
| Overlay | up to half the screen |
| Transcript | the rest, at least 1 |

Below 20 columns or 5 rows, only the text "terminal too small" is drawn.

### Transcript

`LineCache` maps `(block index, width, revision)` to laid-out lines. A block's revision increases when its content changes. The transcript is anchored to its end while `ScrollPos` is `Tail`. Paging up switches to `At { block, line }`, which keeps the view still while new text arrives, and the status bar then shows how many lines are below. The cache keeps at most 20,000 lines and evicts blocks farthest from the view.

### Streaming markdown

`md.EventStream` parses CommonMark with GFM tables. A streaming message keeps `closed`, the byte offset where its last completed top-level block ends. Each update parses from `closed` and replaces only the lines after it. When the message ends, the whole text is parsed once and replaces all lines.

- INV-MD: after the message is done, its lines equal those of a one-shot rendering of the same text at the same width.

During streaming, a reference link whose definition has not arrived appears as text. This can change once at the end.

Markdown maps to styles as follows: headings bold; strong bold; emphasis italic; inline code and code blocks in color index 6; quotes with a `|` prefix; links as `text (url)`. Raw HTML is shown literally. Code blocks do not wrap; they are clipped with `>` in the last column.

### Tool cards

A card has a title line, for example `[ok] edit src/main.blood +3 -1`, and a body. The status is a word, never color alone. A body over 12 lines starts collapsed to its first 3 lines and a line such as `... 41 more lines (Ctrl+E)`. Diffs show `+`, `-` and context prefixes with old and new line numbers, 3 lines of context, and always start expanded while approval is pending.

### Pickers

`@` at a word start opens the file picker and `/` in an empty editor opens the command picker. Both use `fuzzy.Matcher.rank_lines` with a limit of 50. Ranking runs on the file list held in the view state, so typing causes no file access. The list is loaded through `ToolExec.list_files` when the picker opens ([RFC-0009](RFC-0009-built-in-tools.md#file-listing)).

### Session tree

`/tree` opens a panel with one line for each user message, each applied change and undo, and the start of each branch. A branch is indented below the line where it leaves its parent branch, and its first line carries its name. Marks, not color, say where the head is and what is on its path:

```text
  * 0 [main] start
  * 1 user: add a parser
      9 [b1] user: use the library instead
      14 change: src/lib.blood
> @ 5 change: src/parser.blood
```

`>` is the selection, `@` the last line at or above the head on its path, and `*` a line on that path. Only the lines that fit are laid out. The view follows the selection.

### Frame pacing

`draw` runs at most once per 16 ms while events arrive, and at once after a key press.

### Failure modes

| Failure | Response |
|---|---|
| Model output contains escape sequences | Shown as U+FFFD (INV-SAFE) |
| One block of several megabytes | Laid out once per width; bodies over 256 KiB are cut by the tools before they arrive |
| Resize during streaming | Cache entries for the old width are dropped; full repaint |

## Alternatives Considered

- **Inline rendering in the normal screen buffer.** Leaves the transcript in the terminal's scrollback. Rejected: text that scrolled off can no longer be edited, so cards could not collapse and FR1's model of a fixed grid would not apply.
- **Append-only markdown rendering.** Never repaints, but cannot show a table or list correctly while it grows.
- **Re-parse the whole message on every delta.** Quadratic in message length.
- **A retained widget tree with diffing.** More general. Rejected: the cell diff already finds what changed.

## Drawbacks

- The alternate screen means the transcript disappears on exit. `hemoterm session show` prints it.
- One visual jump is possible when a message completes.

## Migration / Rollout

New code in M2, driven by scripted views before the agent exists.

## Testing Strategy

- Snapshot tests of `draw` as plain text for each block type at 80x24, 160x48 and 20x5.
- INV-MD: the CommonMark specification examples, streamed with 100 random chunkings each, against one-shot output.
- Cost: with 10,000 blocks, `draw` lays out no block outside the visible range plus one (counted by the cache).
- Anchoring: while paged up, 1,000 appended lines leave the visible rows unchanged.
- Each status word is present in the text of its card.

## Open Questions

None.

## References

- PRD section 2, `tui`; M2.
- [RFC-0002](RFC-0002-cell-grid-and-width.md), [RFC-0003](RFC-0003-ansi-diff-emitter.md).
