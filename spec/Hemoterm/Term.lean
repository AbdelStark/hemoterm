import Hemoterm.Grapheme
import Hemoterm.Grid
import Hemoterm.Op
import Hemoterm.Style
import Hemoterm.Width

namespace Hemoterm

open Hemoterm.Grapheme
open Hemoterm.Grid
open Hemoterm.Style
open Hemoterm.Width

structure Cursor where
  row : Nat
  col : Nat
  visible : Bool
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

inductive Pos where
  | known (row col : Nat)
  | arbitrary (row : Nat)
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

structure Region where
  top : Nat
  bottom : Nat
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

structure Adversary where
  junk : Nat → Nat → Nat → Nat × Style
  advance : Nat → Nat

structure Term where
  grid : Grid
  tables : Tables
  pen : Style
  pos : Pos
  region : Region
  visible : Bool
  step : Nat
  pending : List Char
  clusterRow : Nat
  clusterCol : Nat
  deriving Repr

def fullRegion (rows : Nat) : Region :=
  { top := 0, bottom := rows }

def Term.blank (size : Size) : Term :=
  let grid := Grid.blank size
  { grid := grid
    tables := emptyTables
    pen := defaultStyle
    pos := .arbitrary 0
    region := fullRegion grid.size.rows
    visible := true
    step := 0
    pending := []
    clusterRow := 0
    clusterCol := 0 }

def clearPending (t : Term) : Term :=
  { t with pending := [], clusterRow := 0, clusterCol := 0 }

@[simp] theorem clearPending_grid (t : Term) : (clearPending t).grid = t.grid := rfl
@[simp] theorem clearPending_tables (t : Term) : (clearPending t).tables = t.tables := rfl
@[simp] theorem clearPending_pen (t : Term) : (clearPending t).pen = t.pen := rfl
@[simp] theorem clearPending_pos (t : Term) : (clearPending t).pos = t.pos := rfl
@[simp] theorem clearPending_region (t : Term) : (clearPending t).region = t.region := rfl
@[simp] theorem clearPending_visible (t : Term) : (clearPending t).visible = t.visible := rfl
@[simp] theorem clearPending_step (t : Term) : (clearPending t).step = t.step := rfl
@[simp] theorem clearPending_pending (t : Term) : (clearPending t).pending = [] := rfl

def Term.rowOf (t : Term) : Nat :=
  match t.pos with
  | .known row _ => row
  | .arbitrary row => row

def Term.colOf (adv : Adversary) (t : Term) : Nat :=
  match t.pos with
  | .known _ col => col
  | .arbitrary _ => min (adv.advance t.step) (t.grid.size.cols - 1)

def stableScalar (c : Char) : Bool :=
  let cp := c.toNat
  (0x20 ≤ cp && cp ≤ 0x7E) ||
    (0x3041 ≤ cp && cp ≤ 0x3096) ||
    (0x30A1 ≤ cp && cp ≤ 0x30FA) ||
    (0x4E00 ≤ cp && cp ≤ 0x9FFF) ||
    (0xAC00 ≤ cp && cp ≤ 0xD7A3)

def clampIndex (n max : Nat) : Nat :=
  if max = 0 then 0 else min n (max - 1)

def junkCell (adv : Adversary) (tables : Tables) (step row col : Nat) : Tables × Cell :=
  let pair := adv.junk step row col
  let (tables, styleIx) := internStyle tables pair.2
  (tables, { glyph := pair.1, style := styleIx, kind := .narrow })

def damage (adv : Adversary) (tables : Tables) (row : Row) (step r c : Nat) : Tables × Row :=
  if c < row.length then
    let (tables, cell) := junkCell adv tables step r c
    (tables, setCell row c cell)
  else
    (tables, row)

def writeRow (adv : Adversary) (tables : Tables) (row : Row) (step r c width glyph style : Nat) :
    Tables × Row :=
  let cutLeft := decide (c > 0) && decide ((getCell row c).kind = .tail)
  let cutRight :=
    decide (c + width < row.length) && decide ((getCell row (c + width - 1)).kind = .lead)
  let (tables, row) := if cutLeft then damage adv tables row step r (c - 1) else (tables, row)
  let (tables, row) := if cutRight then damage adv tables row step r (c + width) else (tables, row)
  let lead : Cell := { glyph, style, kind := if width = 2 then .lead else .narrow }
  let row := setCell row c lead
  let row :=
    if width = 2 then setCell row (c + 1) { glyph := 0, style, kind := .tail } else row
  (tables, row)

def paintCell (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary) : Term :=
  match t.grid.cells.getD row [] with
  | [] => t
  | cells =>
    if col + width > cells.length then t
    else
      let (tables, cells) := writeRow adv t.tables cells t.step row col width glyph styleIx
      { t with
        tables
        grid := { t.grid with cells := setRow t.grid.cells row cells } }

def afterWrite (t : Term) (row col width : Nat) (stable : Bool) : Pos :=
  let next := col + width
  if next ≥ t.grid.size.cols || !stable then .arbitrary row
  else
    match t.pos with
    | .known _ _ => .known row next
    | .arbitrary _ => .arbitrary row

def paintText (adv : Adversary) (t : Term) (row col : Nat) (raw : String) : Term :=
  let text := normalize raw
  let width := putWidth text
  let cut := width = 2 && col + 1 ≥ t.grid.size.cols
  let width := if cut then 1 else width
  let (tables, styleIx) := internStyle t.tables t.pen
  let (tables, glyph) :=
    if cut then (tables, 32)
    else internCluster tables text
  let t := { t with tables }
  let t := paintCell t row col width glyph styleIx adv
  let stable :=
    match text.toList with
    | [ch] => stableScalar ch && !cut
    | _ => false
  { t with pos := afterWrite t row col width stable }

def applyWrite (adv : Adversary) (t : Term) (c : Char) : Term :=
  if continuesCluster t.pending c then
    let pending := t.pending ++ [c]
    let t := paintText adv t t.clusterRow t.clusterCol (String.ofList pending)
    { t with pending }
  else
    let row := t.rowOf
    let col := t.colOf adv
    if row ≥ t.grid.size.rows || col ≥ t.grid.size.cols then t
    else
      let t := paintText adv t row col (String.singleton c)
      { t with pending := [c], clusterRow := row, clusterCol := col }

def eraseCols (adv : Adversary) (row styleIx : Nat) : Term → List Nat → Term
  | t, [] => t
  | t, c :: rest => eraseCols adv row styleIx (paintCell t row c 1 32 styleIx adv) rest

def eraseFrom (adv : Adversary) (t : Term) (row col : Nat) : Term :=
  if row ≥ t.grid.size.rows then t
  else
    let (tables, styleIx) := internStyle t.tables t.pen
    let t := { t with tables }
    eraseCols adv row styleIx t ((List.range t.grid.size.cols).drop col)

def clearGrid (grid : Grid) : Grid :=
  { grid with cells := List.replicate grid.size.rows (List.replicate grid.size.cols blankCell) }

def scrollRow (grid : Grid) (region : Region) (n row : Nat) : Row :=
  if row < region.top || row ≥ region.bottom then grid.cells.getD row []
  else if row + n < region.bottom then grid.cells.getD (row + n) []
  else List.replicate grid.size.cols blankCell

def scrollGrid (grid : Grid) (region : Region) (n : Nat) : Grid :=
  { grid with cells := (List.range grid.size.rows).map (scrollRow grid region n) }

def applySgr (pen : Style) : List Nat → Style
  | [] => pen
  | 0 :: rest => applySgr defaultStyle rest
  | 1 :: rest => applySgr { pen with attrs := pen.attrs ||| boldBit } rest
  | 2 :: rest => applySgr { pen with attrs := pen.attrs ||| dimBit } rest
  | 3 :: rest => applySgr { pen with attrs := pen.attrs ||| italicBit } rest
  | 4 :: rest => applySgr { pen with attrs := pen.attrs ||| underlineBit } rest
  | 7 :: rest => applySgr { pen with attrs := pen.attrs ||| reverseBit } rest
  | 9 :: rest => applySgr { pen with attrs := pen.attrs ||| strikeBit } rest
  | 39 :: rest => applySgr { pen with fg := .default } rest
  | 49 :: rest => applySgr { pen with bg := .default } rest
  | 38 :: 5 :: n :: rest => applySgr { pen with fg := .indexed n } rest
  | 38 :: 2 :: r :: g :: b :: rest => applySgr { pen with fg := .rgb r g b } rest
  | 48 :: 5 :: n :: rest => applySgr { pen with bg := .indexed n } rest
  | 48 :: 2 :: r :: g :: b :: rest => applySgr { pen with bg := .rgb r g b } rest
  | n :: rest =>
    if 30 ≤ n && n ≤ 37 then applySgr { pen with fg := .indexed (n - 30) } rest
    else if 90 ≤ n && n ≤ 97 then applySgr { pen with fg := .indexed (n - 90 + 8) } rest
    else if 40 ≤ n && n ≤ 47 then applySgr { pen with bg := .indexed (n - 40) } rest
    else if 100 ≤ n && n ≤ 107 then applySgr { pen with bg := .indexed (n - 100 + 8) } rest
    else applySgr pen rest

def applyOp (adv : Adversary) (t : Term) : Op → Term
  | .write c => applyWrite adv t c
  | .sgrReset => clearPending { t with pen := defaultStyle }
  | .sgr params => clearPending { t with pen := applySgr t.pen params }
  | .cup row col =>
    clearPending
      { t with pos := .known (clampIndex row t.grid.size.rows) (clampIndex col t.grid.size.cols) }
  | .cuf n =>
    match t.pos with
    | .known row col =>
      clearPending { t with pos := .known row (clampIndex (col + n) t.grid.size.cols) }
    | .arbitrary row => clearPending { t with pos := .arbitrary row }
  | .eraseLine => clearPending (eraseFrom adv t t.rowOf (t.colOf adv))
  | .clear => clearPending { t with grid := clearGrid t.grid }
  | .hideCursor => clearPending { t with visible := false }
  | .showCursor => clearPending { t with visible := true }
  | .beginSync => clearPending t
  | .endSync => clearPending t
  | .setScrollRegion top bottom =>
    if top < bottom && bottom ≤ t.grid.size.rows then
      clearPending { t with region := { top, bottom }, pos := .arbitrary 0 }
    else clearPending t
  | .scrollUp n =>
    clearPending { t with grid := scrollGrid t.grid t.region n, pos := .arbitrary t.rowOf }
  | .resetScrollRegion =>
    clearPending { t with region := fullRegion t.grid.size.rows, pos := .arbitrary 0 }

def Term.stepOp (adv : Adversary) (t : Term) (op : Op) : Term :=
  let t := applyOp adv t op
  { t with step := t.step + 1 }

def Term.run (adv : Adversary) (t : Term) : List Op → Term
  | [] => t
  | op :: rest => Term.run adv (t.stepOp adv op) rest

def Term.Shows (t : Term) (grid : Grid) (cursor : Cursor) : Bool :=
  t.grid.size == grid.size &&
    t.grid.cells == grid.cells &&
    t.pen == defaultStyle &&
    t.region == fullRegion t.grid.size.rows &&
    if cursor.visible then t.visible && t.pos == .known cursor.row cursor.col
    else !t.visible

def blankAdv : Adversary :=
  { junk := fun _ _ _ => (32, defaultStyle), advance := fun _ => 0 }

def advAt (col : Nat) : Adversary :=
  { junk := fun _ _ _ => (32, defaultStyle), advance := fun _ => col }

def sixTerm : Term :=
  Term.blank { rows := 1, cols := 6 }

def emoji : Char :=
  Char.ofNat 0x1F600

#guard clusterWidth (String.singleton emoji) = 2
#guard !stableScalar emoji
#guard stableScalar 'a'
#guard
  let ops : List Op := [.cup 0 0, .write emoji, .write 'x']
  (Term.run (advAt 2) sixTerm ops).grid.cells ≠ (Term.run (advAt 4) sixTerm ops).grid.cells
#guard
  let ops : List Op := [.cup 0 0, .write 'a', .write 'b']
  (Term.run (advAt 2) sixTerm ops).grid.cells = (Term.run (advAt 4) sixTerm ops).grid.cells
#guard
  let junkA : Adversary := { junk := fun _ _ _ => (65, defaultStyle), advance := fun _ => 0 }
  let junkB : Adversary := { junk := fun _ _ _ => (66, defaultStyle), advance := fun _ => 0 }
  let ops : List Op := [.cup 0 0, .write '中', .cup 0 0, .write 'x']
  (Term.run junkA sixTerm ops).grid.cells ≠ (Term.run junkB sixTerm ops).grid.cells
#guard
  let t := Term.run blankAdv sixTerm [.cup 0 0, .write 'a', .sgrReset]
  let g := (put (Grid.blank { rows := 1, cols := 6 }) emptyTables 0 0 6 ["a"] defaultStyle).1
  t.Shows g { row := 0, col := 1, visible := true }
#guard
  let cluster := "e\u0301"
  let size : Size := { rows := 1, cols := 6 }
  let (next, tables, _) := put (Grid.blank size) emptyTables 0 0 6 [cluster] defaultStyle
  let t := Term.run blankAdv (Term.blank size) ([.cup 0 0] ++ cluster.toList.map Op.write)
  t.grid.cells == next.cells && t.tables.clusters == tables.clusters
#guard
  let cluster := "❤️"
  let size : Size := { rows := 1, cols := 6 }
  let (next, tables, _) := put (Grid.blank size) emptyTables 0 0 6 [cluster] defaultStyle
  let t := Term.run blankAdv (Term.blank size) ([.cup 0 0] ++ cluster.toList.map Op.write)
  t.grid.cells == next.cells && t.tables.clusters == tables.clusters
#guard
  let cluster := "🇺🇸"
  let size : Size := { rows := 1, cols := 6 }
  let (next, tables, _) := put (Grid.blank size) emptyTables 0 0 6 [cluster] defaultStyle
  let t := Term.run blankAdv (Term.blank size) ([.cup 0 0] ++ cluster.toList.map Op.write)
  t.grid.cells == next.cells && t.tables.clusters == tables.clusters

end Hemoterm
