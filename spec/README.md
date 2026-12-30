# spec

Lean 4.37.0 package for the hemoterm model. It has no dependencies.

```sh
cd spec
lake build
node check.mjs
lake exe hemoterm-spec golden --out ../parity/golden
```

`lean-toolchain` selects 4.37.0 when elan is installed. CI installs the same release with `tools/install-lean.sh` and checks the archive against `tools/downloads.sha256`.

## Width table

`data/width.tsv` holds Unicode 18.0.0 scalar widths. `Hemoterm.Width` reads that file, `data/pict.tsv`, `data/prepend.tsv` and `data/extend.tsv` at build time. Ambiguous-width characters are narrow.

Regenerate the tables from the pinned Unicode data files:

```sh
node spec/data/generate.mjs
```

The generator downloads each source into `spec/data/.ucd`, checks the SHA-256 recorded in `spec/data/UNICODE`, and rewrites the `.tsv` files.

## Row paint proofs

`Hemoterm.Proofs.PaintSound` proves that the rows step of the emitter paints every cell of `next`, using the definitions in `Emit.lean` and `Term.lean`.

The argument follows the reduced invariant in `docs/spec/evidence/Feasibility.lean`. After column `k`, every earlier cell already shows `next`. A later cell still agrees with `prev` whenever `prev` and `next` agree there. Junk from a halved wide glyph is a narrow cell, and it can only damage a neighbour that the loop visits later.

A style transition leaves the terminal pen equal to the tracked style. A write then reconstructs a single-scalar cell whose width matches its kind. Cursor tracking keeps a known position equal to the real one after each painted cell.

`paintCols_sound` walks one row, including the erase-to-end-of-line case. `row_paint_eq` starts that walk at column 0 from a row that still shows `prev`. `frameRows_sound` repeats the walk for every row. `Hemoterm.Proofs.Diff` then covers scrolling, the frame envelope, `diff_sound` and `diff_no_clear`.

## Golden files

`hemoterm-spec golden --out DIR` writes `diff.jsonl`, `patch.jsonl`, `session.jsonl` and `width.jsonl`. `hemoterm-spec check --kind KIND` recomputes cases from stdin. Formats are in `parity/README.md`. Session chain values are SHA-256, computed in Lean.
