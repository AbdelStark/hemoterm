import Hemoterm.Emit
import Hemoterm.Proofs.Diff
import Hemoterm.Proofs.Patch
import Hemoterm.Proofs.Session

open Hemoterm
open Hemoterm.Grid
open Hemoterm.Style

#print axioms Hemoterm.diff_sound
#print axioms Hemoterm.diff_no_clear
#print axioms Hemoterm.undo_roundtrip
#print axioms Hemoterm.append_get
#print axioms Hemoterm.append_path
#print axioms Hemoterm.fork_path

#guard
  let bold := styled .default .default boldBit
  let (styledRow, tables) := putAt blank6 emptyTables 0 0 "a" bold
  let (next, tables) := putAt styledRow tables 0 1 "b" defaultStyle
  let ops := emitOpsOf tables blank6 next home home none noSync false
  let start := showing tables blank6 home
  (Term.run blankAdv start ops).grid.cells == next.cells &&
    (Term.run blankAdv start (ops.filter (· != Op.sgrReset))).grid.cells != next.cells

#guard
  let glyph := String.singleton emoji
  let (wide, tables) := putAt blank6 emptyTables 0 0 glyph defaultStyle
  let (next, tables) := putAt wide tables 0 2 "x" defaultStyle
  let ops := emitOpsOf tables blank6 next home home none noSync false
  let start := showing tables blank6 home
  let trusted : List Op :=
    [.hideCursor, .cup 0 0, .write emoji, .write 'x', .cup 0 0, .showCursor]
  (Term.run (advAt 4) start ops).Shows next home &&
    (Term.run (advAt 4) start trusted).grid.cells != next.cells
