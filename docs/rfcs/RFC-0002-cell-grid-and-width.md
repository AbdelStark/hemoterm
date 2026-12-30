# RFC-0002: Cell grid and glyph width

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M2

## Summary

A frame is a rectangular grid of 8-byte cells. A cell is a narrow glyph, the lead of a wide glyph, or the tail of one. All text enters the grid through one function that segments grapheme clusters, measures them with a pinned width rule and replaces anything a terminal could interpret. Lean and Blood check their width tables against each other for every Unicode scalar.

## Motivation

PRD section 6 names width disagreement as the first risk: CJK, emoji and combining marks desynchronize the cursor. The mitigation it asks for is a shared table and normalization inside the grid. Untrusted text (model output, file contents, command output) also reaches the grid, so the grid is where escape sequences must stop.

## Goals

- Every grid that reaches the emitter satisfies INV-GRID.
- No control character can be stored in a cell.
- Width in Blood equals width in Lean for all 1,112,064 scalars.

## Non-Goals

- Font shaping, ligatures and bidirectional reordering.
- Detecting the width table of the user's terminal.

## Proposed Design

```blood
namespace hemoterm.tui

/// kind: 0 tail of a wide glyph, 1 narrow, 2 lead of a wide glyph.
@derive(Copy, Eq, Show) pub struct Cell { priv glyph: u32, priv style: u16, priv kind: u8 }

@derive(Copy, Eq, Show) pub enum Color { Default, Indexed { n: u8 }, Rgb { r: u8, g: u8, b: u8 } }
/// attrs bits: 0 bold, 1 dim, 2 italic, 3 underline, 4 reverse, 5 strike.
@derive(Copy, Eq, Show) pub struct Style { pub fg: Color, pub bg: Color, pub attrs: u8 }

@derive(Copy, Eq, Show) pub struct Size { pub rows: u16, pub cols: u16 }        // rows 1..=512, cols 1..=1024
pub struct Tables { priv styles: Vec<Style>, priv clusters: Vec<str> }
pub struct Grid { priv size: Size, priv cells: Vec<Cell> }

pub fn Grid.blank(size: Size) -> Grid
/// Writes `text` from (row, col) and stops at `limit` (exclusive column). Returns the column after the last cell.
pub fn Grid.put(mut g: Grid, mut t: Tables, row: u16, col: u16, limit: u16, text: str, style: Style) -> u16
pub fn Grid.fill(mut g: Grid, mut t: Tables, row: u16, col: u16, limit: u16, style: Style)
pub fn cluster_width(cluster: str) -> u8 ensures { w => w >= 1 && w <= 2 }
```

`glyph` holds a Unicode scalar, or an index into `Tables.clusters` when bit 31 is set. `style` indexes `Tables.styles`; index 0 is the default style. `BLANK` is a space in style 0. Both grids of a renderer share one `Tables`, so equal indices mean equal content. A tail stores glyph 0 and its lead's style.

### Invariants

| ID | Invariant |
|---|---|
| INV-GRID | A tail is always preceded by a lead, a lead is always followed by a tail in the same row, and column 0 is never a tail |
| INV-SAFE | No cell contains a C0 control, DEL, a C1 control, a line or paragraph separator, or a bidirectional formatting control |

The fields are private, so `put` and `fill` are the only writers and carry both invariants. Writing over half of a wide glyph replaces the other half with `BLANK`.

### Normalization

`put` walks grapheme clusters with `std.text.next_grapheme` and applies, in order:

1. A cluster containing a scalar excluded by INV-SAFE becomes U+FFFD, width 1. Tabs and newlines are the caller's concern and never reach `put`.
2. A cluster of width 0, such as a lone combining mark, becomes U+FFFD.
3. A cluster longer than 32 bytes or 8 scalars becomes U+FFFD.
4. A wide cluster that would cross `limit` is not written; the remaining column becomes `BLANK` in the given style.

### Width rule

The width of a cluster is the value of `std.text.grapheme_width` in the pinned standard library (Unicode 18.0.0): the width of its first scalar, raised to 2 by U+FE0F, an emoji modifier, a ZWJ sequence, a flag pair, or a wide scalar after a prepended mark. Ambiguous-width characters are narrow.

`spec/data/width.tsv` lists the scalar widths as ranges. The Lean model reads its table from that file at build time. A test in `tui/` compares the file with `std.text.char_width` for every scalar. Neither side is generated from the other, so a compiler upgrade that changes a width fails the test instead of silently changing frames.

### Table growth

`styles` holds at most 4,096 entries and `clusters` at most 65,536. When either is full, the renderer drops both tables, rebuilds the next frame and repaints in full.

### Failure modes

| Failure | Response |
|---|---|
| Terminal smaller than 5 by 20 | The layout shows "terminal too small" ([RFC-0004](RFC-0004-transcript-layout-and-widgets.md)) |
| Size above the limits | The grid is clamped; the rest of the terminal stays blank |
| Terminal disagrees about a cluster's width | One glyph may look wrong; the emitter re-anchors after it ([RFC-0003](RFC-0003-ansi-diff-emitter.md#cursor-trust)) |

## Alternatives Considered

- **Own width table generated into Blood source.** This is the literal reading of the PRD. Rejected: the standard library already ships the table, and an exhaustive comparison gives the same guarantee without a second copy.
- **Query the terminal with cursor position reports.** Accurate per terminal. Rejected: it adds a round trip, breaks replay, and does not exist in recorded output.
- **Store the full cluster in each cell.** Simpler, but a cell becomes 24 bytes and comparison follows pointers.
- **Drop unsafe characters silently.** Rejected: the user should see that something was there.

## Drawbacks

- Ambiguous-width characters are wrong for users who configure them as wide.
- Long emoji sequences are replaced rather than shown.

## Migration / Rollout

New code. A width change is a specification change under [RFC-0015](RFC-0015-parity-and-change-isolation.md#change-isolation).

## Testing Strategy

- Exhaustive width comparison over all scalars, in Blood and in Lean, by range file.
- Cluster widths for every line of the Unicode `emoji-test.txt` file.
- Property: 10,000 random `put` and `fill` sequences keep INV-GRID and INV-SAFE.
- `put` of each byte string `ESC [ 2 J`, U+009B, U+202E and DEL stores U+FFFD.
- Overwriting the lead and the tail of a wide glyph at columns 0, 1 and the last two columns.

## Open Questions

None.

## References

- PRD section 6, risk 1; FR7.
- Unicode Standard Annexes 11 and 29; UTS 51.
