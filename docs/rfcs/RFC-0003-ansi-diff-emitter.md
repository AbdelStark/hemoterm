# RFC-0003: ANSI diff emitter

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M1 (model), M2 (Blood)

## Summary

This RFC fixes the exact bytes that turn a terminal showing one frame into a terminal showing the next. The algorithm visits changed cells in row-major order, moves with absolute or forward relative motion, sets styles by a fixed rule, and never relies on a cursor position that terminals disagree about. Lean and Blood must emit identical bytes.

## Motivation

FR1 requires reconstruction of `next` from `prev` without full-screen clears. FR7 requires a proof of it. FR8 requires byte equality with the Lean model, so "some valid sequence" is not enough: every choice needs a rule.

## Goals

- For grids of equal size, the output reconstructs `next` cell for cell and contains no screen clear.
- The output is a function of `(prev, next, cursor, scroll hint, caps)` only.
- Correctness does not depend on what a terminal leaves in a half-overwritten wide glyph.

## Non-Goals

- The shortest possible byte sequence. Output size is budgeted in [08-performance-budget](../spec/08-performance-budget.md), not proved minimal.
- Terminals without absolute cursor addressing.

## Proposed Design

```blood
@derive(Copy, Eq, Show) pub struct Cursor { pub row: u16, pub col: u16, pub visible: bool }
/// Rows `top..bottom` move up by `n`; `n` blank rows enter at the bottom.
@derive(Copy, Eq, Show) pub struct Scroll { pub top: u16, pub bottom: u16, pub n: u16 }
@derive(Copy, Eq, Show) pub struct TermCaps { pub sync: bool }

pub struct Renderer { priv shown: Grid, priv cursor: Cursor, priv tables: Tables, priv fresh: bool }
/// Appends the update to `out` and keeps `next` as the shown grid. Appends nothing if nothing changed.
pub fn Renderer.frame(mut r: Renderer, move next: Grid, cursor: Cursor, hint: Option<Scroll>, caps: TermCaps, mut out: Vec<u8>)
/// Forgets the terminal's state. The next frame repaints everything.
pub fn Renderer.invalidate(mut r: Renderer)
```

`CSI` is `ESC [`. Numbers are decimal without leading zeros. Rows and columns are 0-based in this text and 1-based in the bytes.

### Frame envelope

1. If grid and cursor are unchanged and `fresh` is false, emit nothing.
2. If `caps.sync`, emit `CSI ? 2026 h`. Otherwise, if the cursor is shown, emit `CSI ? 25 l`.
3. If `fresh`, emit `CSI m`, `CSI H`, `CSI 2 J` and treat `prev` as blank.
4. Apply the scroll hint, if any.
5. Emit the rows.
6. If the pen is not default, emit `CSI m`.
7. If the new cursor is visible, move to it, then emit `CSI ? 25 h` if it is currently hidden. If the new cursor is hidden and it is currently shown, emit `CSI ? 25 l`.
8. If `caps.sync`, emit `CSI ? 2026 l`.

Each frame starts with the pen at default and the cursor position unknown.

`fresh` is true for the first frame, after a resize, after `invalidate`, and after a table reset. These are the only cases that clear the screen.

### Scroll hint

For a hint `{top, bottom, n}` with `top < bottom <= rows` and `1 <= n < bottom - top`, emit `CSI top+1 ; bottom r`, `CSI n S`, `CSI r`, and replace `prev` by its scrolled copy. The cursor is unknown afterward. The caller may pass any hint: the rows step repairs whatever the scroll did, so a wrong hint costs bytes and never correctness. The transcript view passes a hint when it advanced by `n` lines and that makes more rows equal than before.

### Rows

For each row `r` from the top, with `prev` and `next` its two versions:

- `last` is one past the last column where they differ, or 0.
- `blank_from` is the start of the trailing run of `BLANK` cells in `next`.

Then for `c` from 0 while `c < last`:

1. If `next[c] == prev[c]` or `next[c]` is a tail, advance by 1.
2. Else if `c >= blank_from` and `last - c >= 4`, move to `(r, c)`, set style 0, emit `CSI K`, and finish the row.
3. Else move to `(r, c)`, set the style, emit the glyph in UTF-8, and advance by its width.

### Cursor trust

After a glyph, the tracked column advances by its width. The position becomes unknown when the glyph ends at the last column, because terminals differ on the pending wrap, or when the glyph is not *stable*. Stable glyphs are single scalars in U+0020 to U+007E, U+3041 to U+3096, U+30A1 to U+30FA, U+4E00 to U+9FFF, or U+AC00 to U+D7A3: printable ASCII, kana, common CJK ideographs and Hangul syllables. Each range has one width class throughout. After any other glyph the next write uses an absolute position. A terminal that disagrees about an emoji therefore displays that emoji wrongly and nothing else.

### Motion

To reach `(r, c)`: nothing if the position is known and equal; `CSI C` or `CSI d C` if the row is known and equal and the target is `d` columns to the right; otherwise `CSI H`, `CSI r+1 H` when `c` is 0, or `CSI r+1 ; c+1 H`.

### Style

To go from style `a` to `b`: nothing if equal; `CSI m` if `b` is default. Otherwise one `CSI .. m` whose parameters are, in order:

1. `0` if some attribute of `a` is absent from `b`; then `a` is treated as default.
2. The codes of attributes in `b` and not in `a`, ascending: bold 1, dim 2, italic 3, underline 4, reverse 7, strike 9.
3. The foreground if it differs: `39` for default; `30 + n` for `n < 8`; `90 + n - 8` for `n < 16`; `38;5;n`; or `38;2;r;g;b`.
4. The background if it differs, with the same codes plus 10.

### Why it is sound

Row-major order gives the invariant used in the Lean proof. After column `k`, every column below `k` shows `next`, and every column at or above `k` that is equal in `prev` and `next` shows it too. Overwriting half of a wide glyph can damage only a neighbour to the right that differs between the grids and is visited later. The left neighbour is safe: if the terminal had a tail at `c`, column `c - 1` already shows a lead of `next`, so `next[c]` is a tail and is skipped. The proof quantifies over the damaged cell's content.

### Terminal session

The host writes `CSI ? 1049 h`, `CSI ? 7 l`, `CSI ? 2004 h` when it starts and the reverse when it ends ([RFC-0016](RFC-0016-cli-and-native-host.md#terminal-setup)). These bytes are not part of a frame.

### Failure modes

| Failure | Response |
|---|---|
| Another program writes to the terminal | The user presses Ctrl+G, which calls `invalidate` |
| Terminal lacks synchronized output | `caps.sync` is false; the cursor is hidden while drawing |
| `next` has another size than `shown` | `frame` treats it as `fresh` |

## Alternatives Considered

- **Emit whole changed rows.** Simple, and common in small libraries. Rejected: a token delta on a 160-column row would cost over 160 bytes instead of about 11.
- **Rewrite short gaps of unchanged cells instead of moving.** Saves one or two bytes at times. Rejected: it adds style and stability conditions to the proof.
- **Compute the cheapest style transition.** Rejected for the same reason; the fixed rule is within a few bytes of it.
- **Trust the table for all glyphs.** Saves about 6 bytes per emoji. Rejected: it turns one wrong width into a corrupted row, which is the PRD's first risk.
- **Prove the hint heuristic.** Unnecessary, since any hint is sound.

## Drawbacks

- Text in scripts outside the stable set, such as Cyrillic or accented Latin, costs a cursor move per changed glyph. The set can grow by a specification change once a script's width is shown to be uniform across the terminals tested.
- Constants such as the erase threshold are frozen by byte parity.

## Migration / Rollout

The Lean emitter lands in M1 and generates golden traces. The Blood emitter lands in M2 against them.

## Testing Strategy

- Byte equality with Lean on golden and random frames ([RFC-0015](RFC-0015-parity-and-change-isolation.md)).
- The output is applied to the first-party `vt` emulator, an implementation this project did not write, and compared by text and style. In the prototype this passed on 3,600 random frames and caught a planted style bug.
- `vt` cannot detect misplaced cursor trust, because it uses the same width table. A second reference terminal in `parity/` takes an adversary seed: it advances by a random 0 to 2 columns after unstable glyphs, moves randomly after the last column, and fills damaged halves with random narrow cells. All final grids must still equal `next`.
- Unit cases: glyph ending at the last column; lead replaced by narrow; narrow replaced by lead over an adjacent lead; erase at threshold 3 and 4; every style transition between 12 representative styles.
- No output for equal frames. No `CSI 2 J` when `fresh` is false.

## Open Questions

- **OPEN QUESTION OQ-2 (owner: AbdelStark, resolve in the M2 terminal survey issue):** may Latin-1, Latin Extended-A, Greek and Cyrillic letters join the stable set? The survey measures advance in at least five terminals.

## References

- FR1, FR7, FR8.
- ECMA-48; the xterm control sequence documentation; the synchronized output proposal (mode 2026).
- [Prototype and proof](../spec/evidence/README.md).
