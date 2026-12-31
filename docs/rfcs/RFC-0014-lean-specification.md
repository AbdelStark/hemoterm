# RFC-0014: Lean specification and proofs

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M1

## Summary

`spec/` is a Lean 4 package that contains executable models of the emitter, a terminal, patches and the session tree, and proves the three properties of FR7 about those same definitions. It has no dependencies, uses no `sorry`, and generates the golden files the Blood code is tested against.

## Motivation

FR7 lists the theorems. FR8 requires Blood to match the Lean byte streams and state transitions. Both are useful only together: a proof about a model that never runs says little about the program, and a second implementation without proof is only a second opinion.

## Goals

- The functions in the theorems are the functions that generate the golden files.
- `lake build` succeeds without `sorry`, extra axioms or `native_decide`.
- A clean build takes under 5 minutes in CI.

## Non-Goals

- Verifying Blood code. The link is differential testing.
- Modelling layout, markdown, fuzzy matching, the agent loop or real terminals' quirks.

## Proposed Design

### Layout

```
spec/
  lean-toolchain            leanprover/lean4:v4.37.0
  lakefile.toml             no dependencies
  VERSION                   integer, raised by every change of behaviour
  data/width.tsv            scalar widths, RFC-0002
  Hemoterm/
    Width.lean              table, cluster width rule
    Grid.lean               Cell, Row, Grid, well-formedness, put
    Style.lean              styles and SGR parameters
    Op.lean                 terminal operations; encode and decode
    Term.lean               terminal model
    Emit.lean               the emitter of RFC-0003
    Patch.lean              splices, apply, inverse, digests as equality
    Commit.lean             commit steps and recovery decision
    Session.lean            append-only tree, heads, forks
    Proofs/*.lean
    Audit.lean              #print axioms for each named theorem
  Main.lean                 the executable
```

### Terminal model

The state is a grid, a pen, a cursor that is either known or arbitrary, a scroll region, and cursor visibility. An `Adversary` supplies what real terminals disagree about: the content left in the damaged half of a wide glyph (any narrow cell), and the cursor column after an unstable glyph or a glyph in the last column (any column).

```lean
structure Adversary where
  junk    : Nat → Nat → Nat → Nat × Style      -- step, row, column
  advance : Nat → Nat                          -- step

def Term.run (adv : Adversary) (t : Term) : List Op → Term
def Op.encode : Op → List Char
def decode : List Char → Option (List Op)
```

### Theorems

```lean
/-- T1. The emitted stream turns a terminal showing `prev` into one showing `next`, for every
adversary, every scroll hint and every pair of well-formed grids of equal size. -/
theorem diff_sound (adv : Adversary) (tables : Tables) (prev next : Grid)
    (cur cur' : Cursor) (hint : Option Scroll) (caps : Caps)
    (hp : WF tables prev) (hn : WF tables next) (hs : prev.size = next.size)
    (hcanon : stylesCanonical tables = true)
    (hcanonC : clustersCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hcur : cur'.visible = true →
      cur'.row < next.size.rows ∧ cur'.col < next.size.cols)
    (t : Term) (ht : t.Shows prev cur = true) (htables : t.tables = tables) :
    ∃ ops,
      decode (emit tables prev next cur cur' hint caps false) = some ops ∧
        (Term.run adv t ops).Shows next cur' = true

/-- T1c. No screen clear in an incremental frame. -/
theorem diff_no_clear (tables : Tables) (prev next : Grid) (cur cur' : Cursor)
    (hint : Option Scroll) (caps : Caps)
    (hs : prev.size = next.size) :
    Op.clear ∉ emitOpsOf tables prev next cur cur' hint caps false

/-- T2. -/
theorem undo_roundtrip (p : Patch) (s s' : FileState) (h : p.apply s = some s') :
    p.inverse.apply s' = some s

/-- T3. -/
theorem append_get   (l : Log) (r : Record) (i : Nat) (h : i < l.length) : (l.append r)[i]? = l[i]?
theorem append_path  (l : Log) (r : Record) (hw : l.WF) (i : Nat) (h : i < l.length) :
    (l.append r).path i = l.path i
theorem fork_path    (l : Log) (to : Nat) (hw : l.WF) (i : Nat) (h : i < l.length) :
    (l.fork to).path i = l.path i
```

`t.Shows g c` means: equal cells everywhere, default pen, full scroll region, and cursor `c` when it is visible. T1 covers wide boundaries, because `WF` grids contain them, and style resets, because cells include styles and the final pen is part of `Shows`.

The executable emitter takes the intern tables and a `fresh` flag. T1 is the incremental case `fresh = false`. `Shows` compares interned glyph indices, so T1 also requires canonical style and cluster tables, well-formed styles, and `t.tables = tables`. A visible target cursor must lie inside the grid, because CUP clamps an out-of-range position.

T1 is split into lemmas: cell painting under junk; cursor tracking; style transition; erase; scrolling; and `decode_encode : decode (ops.flatMap Op.encode) = some ops` for the operations the emitter produces.

The stream is a list of Unicode scalars. UTF-8 encoding happens at output through the Lean library and is checked by byte comparison, not by proof.

### What exists already

[`Feasibility.lean`](../spec/evidence/Feasibility.lean) proves reduced forms of all three: cell painting with arbitrary junk for one row, the splice round trip, and preservation of ancestor chains. It checks in under 2 seconds. `Hemoterm.Proofs.Diff` proves T1 for the full emitter.

### Executable

```
lake exe hemoterm-spec golden --out DIR        # writes golden/{diff,patch,session,width}.jsonl
lake exe hemoterm-spec check  --kind diff      # reads cases on stdin, prints the first mismatch
```

`check` reads JSON lines with inputs and the output that Blood produced, recomputes, and compares. Exit code 0 means equal, 1 mismatch, 2 invalid input.

`--out DIR` writes `DIR/{diff,patch,session,width}.jsonl`. Session lines include SHA-256 chain values computed in Lean. The model has no time and no content, so the time and the body of each record come from the case. Case formats are in [`parity/README.md`](../../parity/README.md).

### Discipline

Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. CI compares the output of `Audit.lean` with a committed list, which also catches `sorryAx`. A source check rejects `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` and, in anything a theorem mentions, `partial`.

### Failure modes

| Failure | Response |
|---|---|
| Lean and Blood disagree | CI fails. RFC-0003, 0007 or 0008 decides who is wrong |
| A toolchain upgrade breaks a proof | The pin stays until a dedicated pull request repairs it |
| T1 takes longer than planned | M1 stays open. M2 needs only the executable model and can start |

## Alternatives Considered

- **Mathlib.** Not needed: the proofs are about lists and functions on naturals. It would dominate build time.
- **A fixed terminal model without adversary.** Easier. Rejected: it would prove the emitter correct only for terminals that behave like the model, and the known disagreements are the PRD's first risk.
- **Prove at the level of operations and leave encoding to tests.** Less work. Rejected: FR7 speaks of the ANSI stream.
- **Bounded model checking.** Would find most bugs, but the PRD requires proofs.

## Drawbacks

- Two implementations of the emitter to maintain.
- The model says nothing about a terminal that violates ECMA-48 in other ways.

## Migration / Rollout

First deliverable of the project. Afterwards `spec/` changes only through [change isolation](RFC-0015-parity-and-change-isolation.md#change-isolation).

## Testing Strategy

- `Audit.lean` names every theorem above, and CI compares the names with this section.
- Vacuity: a concrete example where omitting the reset rule makes the final grid differ, and one where trusting the cursor after an unstable glyph does.
- `golden` run twice gives equal files.
- `check` detects a flipped byte in each kind of file.

## Open Questions

None.

## References

- FR7, FR8, M1.
- L. de Moura, S. Ullrich, "The Lean 4 Theorem Prover and Programming Language", CADE 2021.
