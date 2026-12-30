import Hemoterm.Grapheme
import Hemoterm.Width
import Hemoterm.Style

namespace Hemoterm.Grid

open Hemoterm.Style
open Hemoterm.Width

inductive Kind where
  | tail
  | narrow
  | lead
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

structure Cell where
  glyph : Nat
  style : Nat
  kind : Kind
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

structure Size where
  rows : Nat
  cols : Nat
  deriving DecidableEq, Repr, BEq

structure Tables where
  styles : List Style
  clusters : List String
  deriving DecidableEq, Repr, BEq

structure Grid where
  size : Size
  cells : List (List Cell)
  deriving DecidableEq, Repr, BEq

abbrev Row := List Cell

def blankCell : Cell :=
  { glyph := 32, style := 0, kind := .narrow }

def replacement : String :=
  String.singleton (Char.ofNat 0xFFFD)

def clusterBit : Nat :=
  0x80000000

def clampSize (size : Size) : Size :=
  { rows := min 512 (max 1 size.rows), cols := min 1024 (max 1 size.cols) }

def emptyTables : Tables :=
  { styles := [defaultStyle], clusters := [] }

def isBidi (cp : Nat) : Bool :=
  cp = 0x061C || cp = 0x200E || cp = 0x200F ||
    (0x202A ≤ cp && cp ≤ 0x202E) || (0x2066 ≤ cp && cp ≤ 0x2069)

def unsafeScalar (c : Char) : Bool :=
  let cp := c.toNat
  cp ≤ 0x1F || cp = 0x7F || (0x80 ≤ cp && cp ≤ 0x9F) ||
    cp = 0x2028 || cp = 0x2029 || isBidi cp

def normalize (cluster : String) : String :=
  let chars := cluster.toList
  if chars.any unsafeScalar then replacement
  else if clusterWidth cluster = 0 then replacement
  else if cluster.utf8ByteSize > 32 || chars.length > 8 then replacement
  else cluster

def putWidth (text : String) : Nat :=
  if clusterWidth text ≥ 2 then 2 else 1

def clusterWidthSafe (cluster : String) : Nat :=
  putWidth (normalize cluster)

def setCell (row : Row) (i : Nat) (cell : Cell) : Row :=
  match row, i with
  | [], _ => []
  | _ :: rest, 0 => cell :: rest
  | head :: rest, n + 1 => head :: setCell rest n cell

def getCell (row : Row) (i : Nat) : Cell :=
  row.getD i blankCell

def setRow (rows : List Row) (i : Nat) (row : Row) : List Row :=
  match rows, i with
  | [], _ => []
  | _ :: rest, 0 => row :: rest
  | head :: rest, n + 1 => head :: setRow rest n row

def internStyle (tables : Tables) (style : Style) : Tables × Nat :=
  match tables.styles.findIdx? (· == style) with
  | some i => (tables, i)
  | none => ({ tables with styles := tables.styles ++ [style] }, tables.styles.length)

def internCluster (tables : Tables) (cluster : String) : Tables × Nat :=
  match cluster.toList with
  | [c] => (tables, c.toNat)
  | _ =>
    match tables.clusters.findIdx? (· == cluster) with
    | some i => (tables, clusterBit + i)
    | none =>
      ({ tables with clusters := tables.clusters ++ [cluster] }, clusterBit + tables.clusters.length)

def leftCut (row : Row) (col : Nat) : Bool :=
  decide (col > 0) && decide ((getCell row col).kind = .tail)

def rightCut (row : Row) (col width : Nat) : Bool :=
  decide (col + width < row.length) && decide ((getCell row (col + width - 1)).kind = .lead)

def repairCuts (row : Row) (col width : Nat) : Row :=
  let repaired := if leftCut row col then setCell row (col - 1) blankCell else row
  if rightCut row col width then setCell repaired (col + width) blankCell else repaired

def writeGlyph (row : Row) (col width glyph style : Nat) : Row :=
  let row := repairCuts row col width
  let lead : Cell :=
    { glyph, style, kind := if width = 2 then .lead else .narrow }
  let row := setCell row col lead
  if width = 2 then setCell row (col + 1) { glyph := 0, style, kind := .tail }
  else row

def writeAt (grid : Grid) (row col width glyph style : Nat) : Grid :=
  match grid.cells.getD row [] with
  | [] => grid
  | cells => { grid with cells := setRow grid.cells row (writeGlyph cells col width glyph style) }

def blank (size : Size) : Grid :=
  let size := clampSize size
  { size, cells := List.replicate size.rows (List.replicate size.cols blankCell) }

def glyphChars (tables : Tables) (glyph : Nat) : List Char :=
  if glyph ≥ clusterBit then
    match tables.clusters[glyph - clusterBit]? with
    | some text => text.toList
    | none => [' ']
  else
    [Char.ofNat glyph]

def cellLead (tables : Tables) (cell : Cell) : Char :=
  (glyphChars tables cell.glyph).headD ' '

def breaksFrom (tables : Tables) (prev next : Cell) : Bool :=
  next.kind = .tail ||
    !Hemoterm.Grapheme.continuesCluster (glyphChars tables prev.glyph) (cellLead tables next)

def rowBreakWalk (tables : Tables) (row : Row) (prev : Option Cell) (i : Nat) : Bool :=
  if i ≥ row.length then true
  else
    let cell := getCell row i
    if cell.kind = .tail then rowBreakWalk tables row prev (i + 1)
    else
      match prev with
      | none => rowBreakWalk tables row (some cell) (i + 1)
      | some p => breaksFrom tables p cell && rowBreakWalk tables row (some cell) (i + 1)
termination_by row.length - i

def rowBreakOk (tables : Tables) (row : Row) : Bool :=
  rowBreakWalk tables row none 0

def gridBreakOk (tables : Tables) (grid : Grid) : Bool :=
  grid.cells.all (rowBreakOk tables)

def prevBreakCol (row : Row) (i : Nat) : Option Nat :=
  if i = 0 then none
  else
    let j := i - 1
    if (getCell row j).kind = .tail then
      if j = 0 then none else some (j - 1)
    else some j

def blankWide (row : Row) (i : Nat) : Row :=
  if i ≥ row.length then row
  else writeGlyph row i 1 32 0

def continuesIntoSpace (tables : Tables) (cell : Cell) : Bool :=
  Hemoterm.Grapheme.continuesCluster (glyphChars tables cell.glyph) ' '

def repairBreakFuel (tables : Tables) (row : Row) (fuel i : Nat) : Row :=
  match fuel with
  | 0 => row
  | fuel + 1 =>
    if i ≥ row.length then row
    else if (getCell row i).kind = .tail then
      repairBreakFuel tables row fuel (i + 1)
    else
      match prevBreakCol row i with
      | none => repairBreakFuel tables row fuel (i + 1)
      | some pCol =>
        if breaksFrom tables (getCell row pCol) (getCell row i) then
          repairBreakFuel tables row fuel (i + 1)
        else if continuesIntoSpace tables (getCell row pCol) then
          repairBreakFuel tables (blankWide row pCol) fuel i
        else
          repairBreakFuel tables (blankWide row i) fuel (i + 1)

def repairBreaks (tables : Tables) (row : Row) : Row :=
  repairBreakFuel tables row (2 * row.length + 1) 0

def repairAt (grid : Grid) (tables : Tables) (row : Nat) : Grid :=
  match grid.cells.getD row [] with
  | [] => grid
  | cells => { grid with cells := setRow grid.cells row (repairBreaks tables cells) }

def putCluster (grid : Grid) (tables : Tables) (row col limit : Nat) (cluster : String)
    (styleIx : Nat) : Grid × Tables × Nat :=
  if col ≥ limit then (grid, tables, col)
  else
    let text := normalize cluster
    let width := putWidth text
    if width = 2 && col + 1 ≥ limit then
      (repairAt (writeAt grid row col 1 32 styleIx) tables row, tables, col + 1)
    else if col + width > grid.size.cols then
      (grid, tables, col)
    else
      let (tables, glyph) := internCluster tables text
      (repairAt (writeAt grid row col width glyph styleIx) tables row, tables, col + width)

def putLoop (grid : Grid) (tables : Tables) (row col limit : Nat) (clusters : List String)
    (styleIx : Nat) : Grid × Tables × Nat :=
  match clusters with
  | [] => (grid, tables, col)
  | cluster :: rest =>
    if col ≥ limit then (grid, tables, col)
    else
      let (grid, tables, col) := putCluster grid tables row col limit cluster styleIx
      putLoop grid tables row col limit rest styleIx

def put (grid : Grid) (tables : Tables) (row col limit : Nat) (clusters : List String)
    (style : Style) : Grid × Tables × Nat :=
  if row ≥ grid.size.rows then (grid, tables, col)
  else
    let (tables, styleIx) := internStyle tables style
    putLoop grid tables row col (min limit grid.size.cols) clusters styleIx

def fillLoop (grid : Grid) (tables : Tables) (row col limit styleIx : Nat) : Grid :=
  if col ≥ limit then grid
  else
    let grid := repairAt (writeAt grid row col 1 32 styleIx) tables row
    fillLoop grid tables row (col + 1) limit styleIx

def fill (grid : Grid) (tables : Tables) (row col limit : Nat) (style : Style) : Grid × Tables :=
  if row ≥ grid.size.rows then (grid, tables)
  else
    let (tables, styleIx) := internStyle tables style
    (fillLoop grid tables row col (min limit grid.size.cols) styleIx, tables)

def glyphText (tables : Tables) (glyph : Nat) : Option String :=
  if glyph ≥ clusterBit then tables.clusters[glyph - clusterBit]?
  else if glyph.isValidChar then some (String.singleton (Char.ofNat glyph))
  else none

def cellWidthOf (cell : Cell) : Nat :=
  if cell.kind = .lead then 2 else 1

def cellOk (tables : Tables) (cell : Cell) : Bool :=
  if cell.kind = .tail then cell.glyph = 0 && cell.style < tables.styles.length
  else if cell.style ≥ tables.styles.length then false
  else
    match glyphText tables cell.glyph with
    | none => false
    | some text =>
      text.toList.all (fun c => !unsafeScalar c) &&
        clusterWidth text ≠ 0 &&
        Hemoterm.Grapheme.singleCluster text.toList &&
        Hemoterm.Grapheme.writesContinue text.toList &&
        normalize text == text &&
        putWidth text == cellWidthOf cell

def cellPairOk (row : Row) (i : Nat) : Bool :=
  match (getCell row i).kind with
  | .lead =>
    i + 1 < row.length &&
      (getCell row (i + 1)).kind = .tail &&
      (getCell row (i + 1)).glyph = 0 &&
      (getCell row (i + 1)).style = (getCell row i).style
  | .tail =>
    i > 0 && (getCell row (i - 1)).kind = .lead
  | .narrow =>
    (i = 0 || (getCell row (i - 1)).kind ≠ .lead) &&
      (i + 1 = row.length || (getCell row (i + 1)).kind ≠ .tail)

def rowOk (row : Row) : Bool :=
  (List.range row.length).all (cellPairOk row)

def rowSafe (tables : Tables) (row : Row) : Bool :=
  row.all (cellOk tables)

def Grid.wf (tables : Tables) (grid : Grid) : Bool :=
  decide (grid.size.rows ≥ 1) && decide (grid.size.cols ≥ 1) &&
    decide (grid.size.rows ≤ 512) && decide (grid.size.cols ≤ 1024) &&
    grid.cells.length == grid.size.rows &&
    grid.cells.all (fun row =>
      row.length == grid.size.cols && rowOk row && rowSafe tables row &&
        rowBreakOk tables row) &&
    decide (tables.styles.length ≥ 1) && tables.styles[0]? == some defaultStyle

def WF (tables : Tables) (grid : Grid) : Prop :=
  Grid.wf tables grid = true

theorem range_all (n : Nat) (p : Nat → Bool) (h : ∀ i, i < n → p i = true) :
    (List.range n).all p = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.range_succ, List.all_append, ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    exact h n (Nat.lt_succ_self n)

theorem getCell_replicate (cols i : Nat) (h : i < cols) :
    getCell (List.replicate cols blankCell) i = blankCell := by
  induction cols generalizing i with
  | zero => cases h
  | succ cols ih =>
    cases i with
    | zero => simp [List.replicate, getCell]
    | succ i =>
      simp [List.replicate, getCell, List.getD]
      exact ih i (Nat.succ_lt_succ_iff.mp h)

theorem blank_kind (cols i : Nat) (h : i < cols) :
    (getCell (List.replicate cols blankCell) i).kind = Kind.narrow := by
  rw [getCell_replicate cols i h]
  rfl

theorem blank_row_ok (cols : Nat) : rowOk (List.replicate cols blankCell) = true := by
  unfold rowOk
  apply range_all
  intro i hi
  have hi' : i < cols := by simpa [List.length_replicate] using hi
  unfold cellPairOk
  rw [blank_kind cols i hi']
  simp [List.length_replicate]
  constructor
  · by_cases h0 : i = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hi1 : i - 1 < cols := Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi'
      rw [blank_kind cols (i - 1) hi1]
      decide
  · by_cases hlast : i + 1 = cols
    · exact Or.inl hlast
    · refine Or.inr ?_
      have hi1 : i + 1 < cols := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hi') hlast
      rw [blank_kind cols (i + 1) hi1]
      decide

theorem char_toNat_lt_clusterBit (c : Char) : c.toNat < clusterBit := by
  have hv := c.valid
  simp [UInt32.isValidChar, Nat.isValidChar] at hv
  cases hv with
  | inl h =>
    unfold clusterBit
    omega
  | inr h =>
    unfold clusterBit
    omega

theorem char_toNat_valid (c : Char) : c.toNat.isValidChar := by
  have hv := c.valid
  simp [UInt32.isValidChar, Nat.isValidChar] at hv ⊢
  exact hv

theorem glyphText_scalar (tables : Tables) (c : Char) :
    glyphText tables c.toNat = some (String.singleton c) := by
  have hlt : ¬ c.toNat ≥ clusterBit := Nat.not_le_of_lt (char_toNat_lt_clusterBit c)
  have hv : c.toNat.isValidChar := char_toNat_valid c
  simp [glyphText, hlt, hv, Char.ofNat_toNat]

theorem glyphText_space (tables : Tables) :
    glyphText tables 32 = some " " := by
  have h : (32 : Nat) = ' '.toNat := by decide
  rw [h, glyphText_scalar]
  decide

theorem clusterWidth_space : clusterWidth " " = 1 := by
  decide

theorem clusterWidth_replacement : clusterWidth replacement = 1 := by
  decide

theorem normalize_space : normalize " " = " " := by
  unfold normalize
  simp [clusterWidth_space]
  decide

theorem putWidth_space : putWidth " " = 1 := by
  unfold putWidth
  simp [clusterWidth_space]

theorem blank_cell_ok (tables : Tables) (h : tables.styles.length ≥ 1) :
    cellOk tables blankCell = true := by
  have hs : ¬ (0 ≥ tables.styles.length) := by omega
  unfold cellOk
  simp [hs, blankCell, glyphText_space, clusterWidth_space,
    Hemoterm.Grapheme.singleCluster_singleton, Hemoterm.Grapheme.writesContinue_singleton,
    normalize_space, putWidth_space, cellWidthOf]
  decide

theorem blank_row_safe (tables : Tables) (cols : Nat) (h : tables.styles.length ≥ 1) :
    rowSafe tables (List.replicate cols blankCell) = true := by
  induction cols with
  | zero => simp [rowSafe]
  | succ n ih =>
    simp [rowSafe, List.replicate, List.all_cons, blank_cell_ok tables h]

theorem glyphChars_space (tables : Tables) : glyphChars tables 32 = [' '] := by
  have hlt : ¬ (32 : Nat) ≥ clusterBit := by decide
  simp [glyphChars, hlt]

theorem gcb_space : Hemoterm.Grapheme.gcb ' ' = 0 :=
  rfl

theorem incb_space : Hemoterm.Grapheme.incb ' ' = 0 :=
  rfl

theorem continues_space_space :
    Hemoterm.Grapheme.continuesCluster [' '] ' ' = false := by
  simp [Hemoterm.Grapheme.continuesCluster, Hemoterm.Grapheme.noBreak,
    Hemoterm.Grapheme.isControlClass, Hemoterm.Grapheme.gb9c, Hemoterm.Grapheme.gb11,
    gcb_space, incb_space, inFlag]

theorem cellLead_space (tables : Tables) : cellLead tables blankCell = ' ' := by
  simp [cellLead, blankCell, glyphChars_space]

theorem breaksFrom_space (tables : Tables) :
    breaksFrom tables blankCell blankCell = true := by
  unfold breaksFrom
  simp [blankCell]
  have hlead : cellLead tables { glyph := 32, style := 0, kind := .narrow } = ' ' :=
    cellLead_space tables
  rw [glyphChars_space, hlead, continues_space_space]

theorem blank_row_breakWalk (tables : Tables) (cols i : Nat) (prev : Option Cell)
    (hprev : prev = none ∨ prev = some blankCell) :
    rowBreakWalk tables (List.replicate cols blankCell) prev i = true := by
  suffices ∀ n i prev,
      cols - i = n →
        (prev = none ∨ prev = some blankCell) →
          rowBreakWalk tables (List.replicate cols blankCell) prev i = true by
    exact this (cols - i) i prev rfl hprev
  intro n
  induction n with
  | zero =>
    intro i prev hlen _
    have hi : i ≥ cols := by omega
    unfold rowBreakWalk
    simp [List.length_replicate, hi]
  | succ n ih =>
    intro i prev hlen hprev
    have hi : ¬ i ≥ cols := by omega
    have hi' : i < cols := Nat.lt_of_not_ge hi
    have hnext : cols - (i + 1) = n := by omega
    unfold rowBreakWalk
    have hge : ¬ i ≥ (List.replicate cols blankCell).length := by
      simp [List.length_replicate, hi]
    rw [ite_eq_right hge]
    rw [getCell_replicate cols i hi']
    have htail : ¬ blankCell.kind = Kind.tail := by
      simp [blankCell]
    rw [ite_eq_right htail]
    cases prev with
    | none =>
      exact ih (i + 1) (some blankCell) hnext (Or.inr rfl)
    | some p =>
      have hp : p = blankCell := by
        cases hprev with
        | inl h => cases h
        | inr h => cases h; rfl
      subst hp
      simp [breaksFrom_space]
      exact ih (i + 1) (some blankCell) hnext (Or.inr rfl)

theorem blank_row_break (tables : Tables) (cols : Nat) :
    rowBreakOk tables (List.replicate cols blankCell) = true :=
  blank_row_breakWalk tables cols 0 none (Or.inl rfl)

theorem replicate_all {α : Type} (n : Nat) (a : α) (p : α → Bool) (h : p a = true) :
    (List.replicate n a).all p = true := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate, List.all_cons, h, ih]

theorem blank_wf (size : Size) : Grid.wf emptyTables (blank size) = true := by
  have hrows : (clampSize size).rows ≥ 1 := by simp [clampSize]; omega
  have hcols : (clampSize size).cols ≥ 1 := by simp [clampSize]; omega
  have hrows' : (clampSize size).rows ≤ 512 := by simp [clampSize]; omega
  have hcols' : (clampSize size).cols ≤ 1024 := by simp [clampSize]; omega
  have hrow :
      (fun row =>
          row.length == (clampSize size).cols && rowOk row &&
            rowSafe emptyTables row && rowBreakOk emptyTables row)
        (List.replicate (clampSize size).cols blankCell) = true := by
    simp [List.length_replicate, blank_row_ok (clampSize size).cols,
      blank_row_safe emptyTables _ (by simp [emptyTables]),
      blank_row_break emptyTables (clampSize size).cols]
  have hall :=
    replicate_all (clampSize size).rows (List.replicate (clampSize size).cols blankCell)
      (fun row =>
        row.length == (clampSize size).cols && rowOk row && rowSafe emptyTables row &&
          rowBreakOk emptyTables row) hrow
  unfold Grid.wf blank
  rw [hall]
  simp [emptyTables, List.length_replicate, hrows, hcols, hrows', hcols']

theorem setCell_length (row : Row) (i : Nat) (cell : Cell) :
    (setCell row i cell).length = row.length := by
  induction row generalizing i with
  | nil => simp [setCell]
  | cons head rest ih =>
    cases i with
    | zero => simp [setCell]
    | succ i => simp [setCell, ih]

theorem getCell_setCell_eq (row : Row) (i : Nat) (cell : Cell) (h : i < row.length) :
    getCell (setCell row i cell) i = cell := by
  induction row generalizing i with
  | nil => cases h
  | cons head rest ih =>
    cases i with
    | zero => simp [getCell, setCell]
    | succ i =>
      simp [getCell, setCell, List.getD]
      exact ih i (Nat.succ_lt_succ_iff.mp h)

theorem getCell_setCell_ne (row : Row) (i j : Nat) (cell : Cell) (h : i ≠ j) :
    getCell (setCell row i cell) j = getCell row j := by
  induction row generalizing i j with
  | nil => simp [getCell, setCell]
  | cons head rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => cases h rfl
      | succ j => simp [getCell, setCell, List.getD]
    | succ i =>
      cases j with
      | zero => simp [getCell, setCell, List.getD]
      | succ j =>
        simp [getCell, setCell, List.getD]
        exact ih i j (fun eq => h (congrArg Nat.succ eq))

theorem repairCuts_length (row : Row) (col width : Nat) :
    (repairCuts row col width).length = row.length := by
  unfold repairCuts
  split <;> split <;> simp [setCell_length]

theorem writeGlyph_length (row : Row) (col width glyph style : Nat) :
    (writeGlyph row col width glyph style).length = row.length := by
  unfold writeGlyph
  split <;> simp [setCell_length, repairCuts_length]

theorem setRow_length (rows : List Row) (i : Nat) (row : Row) :
    (setRow rows i row).length = rows.length := by
  induction rows generalizing i with
  | nil => simp [setRow]
  | cons head rest ih =>
    cases i with
    | zero => simp [setRow]
    | succ i => simp [setRow, ih]

theorem putWidth_one_or_two (text : String) : putWidth text = 1 ∨ putWidth text = 2 := by
  unfold putWidth
  split <;> simp

theorem replacement_safe : replacement.toList.all (fun c => !unsafeScalar c) = true := by
  decide

theorem normalize_eq (cluster : String) :
    normalize cluster =
      if cluster.toList.any unsafeScalar then replacement
      else if clusterWidth cluster = 0 then replacement
      else if cluster.utf8ByteSize > 32 || cluster.toList.length > 8 then replacement
      else cluster := by
  rfl

theorem normalize_safe (cluster : String) :
    (normalize cluster).toList.all (fun c => !unsafeScalar c) = true := by
  rw [normalize_eq]
  split
  · exact replacement_safe
  · split
    · exact replacement_safe
    · split
      · exact replacement_safe
      · rename_i hAny hWidth hLen
        simp [Bool.not_eq_true, List.any_eq_true] at hAny
        simp [List.all_eq_true]
        intro c hc
        simp [hAny c hc]

theorem normalize_width (cluster : String) :
    putWidth (normalize cluster) = 1 ∨ putWidth (normalize cluster) = 2 :=
  putWidth_one_or_two (normalize cluster)

theorem normalize_replacement : normalize replacement = replacement := by
  unfold normalize
  have hany : replacement.toList.any unsafeScalar = false := by
    decide
  simp [hany, clusterWidth_replacement]

theorem normalize_width_ne_zero (cluster : String) :
    clusterWidth (normalize cluster) ≠ 0 := by
  rw [normalize_eq]
  split
  · simp [clusterWidth_replacement]
  · split
    · simp [clusterWidth_replacement]
    · split
      · simp [clusterWidth_replacement]
      · rename_i _ hWidth _
        exact hWidth

theorem normalize_normalize (cluster : String) :
    normalize (normalize cluster) = normalize cluster := by
  rw [normalize_eq cluster]
  split
  · exact normalize_replacement
  · split
    · exact normalize_replacement
    · split
      · exact normalize_replacement
      · rename_i hAny hWidth hLen
        rw [normalize_eq]
        simp [hAny, hWidth, hLen]

theorem writesContinue_of_hsingle (text : String)
    (h : text.toList.length = 1 ∨ Hemoterm.Grapheme.singleCluster text.toList = true) :
    Hemoterm.Grapheme.writesContinue text.toList = true := by
  cases h with
  | inl hlen =>
    cases ht : text.toList with
    | nil => simp [ht] at hlen
    | cons c rest =>
      cases rest with
      | nil => exact Hemoterm.Grapheme.writesContinue_singleton c
      | cons d ds => simp [ht] at hlen
  | inr hs =>
    exact Hemoterm.Grapheme.writesContinue_of_singleCluster text.toList hs

theorem singleCluster_of_hsingle (text : String)
    (h : text.toList.length = 1 ∨ Hemoterm.Grapheme.singleCluster text.toList = true) :
    Hemoterm.Grapheme.singleCluster text.toList = true := by
  cases h with
  | inl hlen =>
    cases ht : text.toList with
    | nil => simp [ht] at hlen
    | cons c rest =>
      cases rest with
      | nil => exact Hemoterm.Grapheme.singleCluster_singleton c
      | cons d ds => simp [ht] at hlen
  | inr hs => exact hs

theorem internStyle_default (tables : Tables) (style : Style)
    (h : tables.styles[0]? = some defaultStyle) :
    (internStyle tables style).1.styles[0]? = some defaultStyle := by
  unfold internStyle
  split
  · exact h
  · cases hs : tables.styles with
    | nil => simp [hs] at h
    | cons head rest =>
      simp [hs] at h ⊢
      exact h

theorem internStyle_len (tables : Tables) (style : Style) :
    (internStyle tables style).2 < (internStyle tables style).1.styles.length ∨
      tables.styles = [] := by
  unfold internStyle
  split
  · rename_i i hi
    exact Or.inl (List.findIdx?_eq_some_iff_getElem.mp hi).1
  · simp

theorem internCluster_styles (tables : Tables) (cluster : String) :
    (internCluster tables cluster).1.styles = tables.styles := by
  unfold internCluster
  split
  · rfl
  · split <;> rfl

theorem rowOk_at (row : Row) (i : Nat) (h : rowOk row = true) (hi : i < row.length) :
    cellPairOk row i = true :=
  (List.all_eq_true.mp h) i (List.mem_range.mpr hi)

theorem getCell_lt (row : Row) (i : Nat) (h : i < row.length) :
    getCell row i = row[i] := by
  simp [getCell, List.getD, h]

theorem getCell_repairCuts (row : Row) (col width i : Nat)
    (hi : i < row.length) (hw : width = 1 ∨ width = 2) (hcol : col + width ≤ row.length) :
    getCell (repairCuts row col width) i =
      if leftCut row col && decide (i + 1 = col) then blankCell
      else if rightCut row col width && decide (i = col + width) then blankCell
      else getCell row i := by
  have hcol0 : col < row.length := by omega
  unfold repairCuts
  cases hL : leftCut row col <;> cases hR : rightCut row col width
  · simp
  · simp
    by_cases hiR : i = col + width
    · subst hiR
      have hlt : col + width < row.length := by
        simp [rightCut] at hR
        exact hR.1
      simp [getCell_setCell_eq row (col + width) blankCell hlt]
    · simp [hiR, getCell_setCell_ne row (col + width) i blankCell (Ne.symm hiR)]
  · simp
    have hcolpos : col > 0 := by
      simp [leftCut] at hL
      exact hL.1
    by_cases hiL : i + 1 = col
    · have hi' : i = col - 1 := by omega
      subst hi'
      have hlt : col - 1 < row.length := by omega
      simp [hiL, getCell_setCell_eq row (col - 1) blankCell hlt]
    · have hne : col - 1 ≠ i := by omega
      simp [hiL, getCell_setCell_ne row (col - 1) i blankCell hne]
  · simp
    have hcolpos : col > 0 := by
      simp [leftCut] at hL
      exact hL.1
    have hlen' : (setCell row (col - 1) blankCell).length = row.length := setCell_length _ _ _
    by_cases hiL : i + 1 = col
    · have hi' : i = col - 1 := by omega
      subst hi'
      have hlt : col - 1 < row.length := by omega
      have hne : col + width ≠ col - 1 := by omega
      simp [hiL, getCell_setCell_ne (setCell row (col - 1) blankCell) (col + width) (col - 1) blankCell hne]
      simp [getCell_setCell_eq row (col - 1) blankCell hlt]
    · by_cases hiR : i = col + width
      · subst hiR
        have hlt : col + width < row.length := by
          simp [rightCut] at hR
          exact hR.1
        have hlt' : col + width < (setCell row (col - 1) blankCell).length := by
          simpa [hlen'] using hlt
        simp [hiL, getCell_setCell_eq _ _ _ hlt']
      · have hneL : col - 1 ≠ i := by omega
        simp [hiL, hiR, getCell_setCell_ne _ (col + width) i blankCell (Ne.symm hiR),
          getCell_setCell_ne row (col - 1) i blankCell hneL]

theorem getCell_writeGlyph (row : Row) (col width glyph style i : Nat)
    (_hi : i < row.length) (hw : width = 1 ∨ width = 2) (hcol : col + width ≤ row.length) :
    getCell (writeGlyph row col width glyph style) i =
      if i = col then { glyph, style, kind := if width = 2 then .lead else .narrow }
      else if width = 2 && decide (i = col + 1) then { glyph := 0, style, kind := .tail }
      else getCell (repairCuts row col width) i := by
  have hlen : (repairCuts row col width).length = row.length := repairCuts_length _ _ _
  have hcol0 : col < row.length := by omega
  unfold writeGlyph
  cases hw with
  | inl hw1 =>
    subst hw1
    simp
    by_cases hic : i = col
    · have : col < (repairCuts row col 1).length := by simpa [hlen] using hcol0
      simp [hic, getCell_setCell_eq _ _ _ this]
    · have : col ≠ i := Ne.symm hic
      simp [hic, getCell_setCell_ne _ col i _ this]
  | inr hw2 =>
    subst hw2
    simp
    by_cases hic : i = col
    · have hne : col + 1 ≠ col := by omega
      simp [hic, getCell_setCell_ne _ (col + 1) col _ hne]
      have : col < (repairCuts row col 2).length := by simpa [hlen] using hcol0
      simp [getCell_setCell_eq _ _ _ this]
    · by_cases hit : i = col + 1
      · have hlt : col + 1 < (repairCuts row col 2).length := by
          simp [hlen]
          omega
        have hlt' : col + 1 < (setCell (repairCuts row col 2) col { glyph, style, kind := .lead }).length := by
          simpa [setCell_length] using hlt
        simp [hit,
          getCell_setCell_eq (setCell (repairCuts row col 2) col { glyph, style, kind := .lead })
            (col + 1) { glyph := 0, style, kind := .tail } hlt']
      · have hneC : col ≠ i := Ne.symm hic
        have hneT : col + 1 ≠ i := Ne.symm hit
        simp [hic, hit,
          getCell_setCell_ne (setCell (repairCuts row col 2) col { glyph, style, kind := .lead })
            (col + 1) i { glyph := 0, style, kind := .tail } hneT,
          getCell_setCell_ne (repairCuts row col 2) col i { glyph, style, kind := .lead } hneC]

def afterCell (row : Row) (col width glyph style i : Nat) : Cell :=
  if i = col then { glyph, style, kind := if width = 2 then .lead else .narrow }
  else if width = 2 && decide (i = col + 1) then { glyph := 0, style, kind := .tail }
  else if leftCut row col && decide (i + 1 = col) then blankCell
  else if rightCut row col width && decide (i = col + width) then blankCell
  else getCell row i

theorem getCell_after (row : Row) (col width glyph style i : Nat)
    (hi : i < row.length) (hw : width = 1 ∨ width = 2) (hcol : col + width ≤ row.length) :
    getCell (writeGlyph row col width glyph style) i = afterCell row col width glyph style i := by
  rw [getCell_writeGlyph row col width glyph style i hi hw hcol]
  unfold afterCell
  by_cases hic : i = col
  · simp [hic]
  · by_cases hit : width = 2 ∧ i = col + 1
    · simp [hit.1, hit.2]
    · have hrepair := getCell_repairCuts row col width i hi hw hcol
      simp [hit, hrepair]

theorem after_at_col (row : Row) (col width glyph style : Nat) :
    afterCell row col width glyph style col =
      { glyph, style, kind := if width = 2 then .lead else .narrow } := by
  simp [afterCell]

theorem after_at_tail (row : Row) (col glyph style : Nat) :
    afterCell row col 2 glyph style (col + 1) = { glyph := 0, style, kind := .tail } := by
  simp [afterCell]

theorem after_left (row : Row) (col width glyph style : Nat)
    (hcol : col > 0) (hcut : leftCut row col = true) :
    afterCell row col width glyph style (col - 1) = blankCell := by
  have hne : col - 1 ≠ col := by omega
  have hadd : col - 1 + 1 = col := Nat.sub_add_cancel (Nat.succ_le_of_lt hcol)
  simp [afterCell, hne, hadd, hcut]

theorem after_right (row : Row) (col width glyph style : Nat)
    (hw : width = 1 ∨ width = 2) (hcut : rightCut row col width = true) :
    afterCell row col width glyph style (col + width) = blankCell := by
  cases hw with
  | inl hw1 =>
    subst hw1
    simp [afterCell, hcut]
  | inr hw2 =>
    subst hw2
    simp [afterCell, hcut]

theorem after_keep (row : Row) (col width glyph style i : Nat)
    (hic : i ≠ col)
    (hit : ¬ (width = 2 ∧ i = col + 1))
    (hil : ¬ (leftCut row col = true ∧ i + 1 = col))
    (hir : ¬ (rightCut row col width = true ∧ i = col + width)) :
    afterCell row col width glyph style i = getCell row i := by
  simp [afterCell, hic, hit, hil, hir]

theorem leftCut_true (row : Row) (col : Nat) :
    leftCut row col = true ↔ col > 0 ∧ (getCell row col).kind = .tail := by
  simp [leftCut]

theorem rightCut_true (row : Row) (col width : Nat) :
    rightCut row col width = true ↔
      col + width < row.length ∧ (getCell row (col + width - 1)).kind = .lead := by
  simp [rightCut]

theorem rowOk_lead (row : Row) (i : Nat) (hok : rowOk row = true) (hi : i < row.length)
    (hk : (getCell row i).kind = .lead) :
    i + 1 < row.length ∧
      (getCell row (i + 1)).kind = .tail ∧
      (getCell row (i + 1)).glyph = 0 ∧
      (getCell row (i + 1)).style = (getCell row i).style := by
  have hp := rowOk_at row i hok hi
  unfold cellPairOk at hp
  simp [hk] at hp
  exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩

theorem rowOk_tail (row : Row) (i : Nat) (hok : rowOk row = true) (hi : i < row.length)
    (hk : (getCell row i).kind = .tail) :
    i > 0 ∧ (getCell row (i - 1)).kind = .lead := by
  have hp := rowOk_at row i hok hi
  unfold cellPairOk at hp
  simp [hk] at hp
  exact hp

theorem rowOk_narrow (row : Row) (i : Nat) (hok : rowOk row = true) (hi : i < row.length)
    (hk : (getCell row i).kind = .narrow) :
    (i = 0 ∨ (getCell row (i - 1)).kind ≠ .lead) ∧
      (i + 1 = row.length ∨ (getCell row (i + 1)).kind ≠ .tail) := by
  have hp := rowOk_at row i hok hi
  unfold cellPairOk at hp
  simp [hk] at hp
  exact hp

theorem lead_not_prev_lead (row : Row) (i : Nat) (hok : rowOk row = true)
    (hi : i < row.length) (hk : (getCell row i).kind = .lead) (hpos : i > 0) :
    (getCell row (i - 1)).kind ≠ .lead := by
  intro hprev
  have hlead := rowOk_lead row (i - 1) hok (by omega) hprev
  have : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
  have : (getCell row i).kind = .tail := by simpa [this] using hlead.2.1
  simp [hk] at this

theorem tail_not_next_tail (row : Row) (i : Nat) (hok : rowOk row = true)
    (hk : (getCell row i).kind = .tail) (hnext : i + 1 < row.length) :
    (getCell row (i + 1)).kind ≠ .tail := by
  intro ht
  have htail := rowOk_tail row (i + 1) hok hnext ht
  have : (getCell row i).kind = .lead := by
    simpa using htail.2
  simp [hk] at this

theorem not_tail_of_prev_not_lead (row : Row) (i : Nat) (hok : rowOk row = true)
    (hi : i < row.length) (_hpos : i > 0)
    (hprev : (getCell row (i - 1)).kind ≠ .lead) :
    (getCell row i).kind ≠ .tail := by
  intro ht
  have := rowOk_tail row i hok hi ht
  exact hprev this.2

theorem not_lead_of_next_not_tail (row : Row) (i : Nat) (hok : rowOk row = true)
    (hi : i < row.length) (_hnext : i + 1 < row.length)
    (hn : (getCell row (i + 1)).kind ≠ .tail) :
    (getCell row i).kind ≠ .lead := by
  intro hl
  have := rowOk_lead row i hok hi hl
  exact hn this.2.1

theorem after_narrow_or_lead (row : Row) (col width glyph style : Nat)
    (hw : width = 1 ∨ width = 2) :
    (afterCell row col width glyph style col).kind = .narrow ∨
      (afterCell row col width glyph style col).kind = .lead := by
  rw [after_at_col]
  cases hw with
  | inl h => simp [h]
  | inr h => simp [h]

theorem blank_not_lead : blankCell.kind ≠ .lead := by
  simp [blankCell]

theorem blank_not_tail : blankCell.kind ≠ .tail := by
  simp [blankCell]

theorem after_col_not_tail (row : Row) (col width glyph style : Nat)
    (hw : width = 1 ∨ width = 2) :
    (afterCell row col width glyph style col).kind ≠ .tail := by
  rw [after_at_col]
  cases hw with
  | inl h => simp [h]
  | inr h => simp [h]

theorem writeGlyph_ok (row : Row) (col width glyph style : Nat)
    (hok : rowOk row = true) (hw : width = 1 ∨ width = 2)
    (hcol : col + width ≤ row.length) :
    rowOk (writeGlyph row col width glyph style) = true := by
  have hlen : (writeGlyph row col width glyph style).length = row.length :=
    writeGlyph_length row col width glyph style
  have hnew (j : Nat) (hj : j < row.length) :
      getCell (writeGlyph row col width glyph style) j =
        afterCell row col width glyph style j :=
    getCell_after row col width glyph style j hj hw hcol
  have hcol0 : col < row.length := by omega
  unfold rowOk
  apply range_all
  intro i hi
  have hi' : i < row.length := by simpa [hlen] using hi
  unfold cellPairOk
  rw [hnew i hi']
  by_cases hic : i = col
  · subst hic
    cases hw with
    | inl hw1 =>
      subst hw1
      rw [after_at_col]
      simp
      constructor
      · by_cases h0 : i = 0
        · exact Or.inl h0
        · refine Or.inr ?_
          have hpos : i > 0 := Nat.pos_of_ne_zero h0
          have hiL : i - 1 < row.length := by omega
          rw [hnew (i - 1) hiL]
          by_cases hcut : leftCut row i = true
          · rw [after_left row i 1 glyph style hpos hcut]
            exact blank_not_lead
          · have hkeep : afterCell row i 1 glyph style (i - 1) = getCell row (i - 1) := by
              apply after_keep
              · omega
              · intro h; omega
              · intro h; exact hcut h.1
              · intro h; omega
            rw [hkeep]
            have hnottail : (getCell row i).kind ≠ .tail := by
              intro ht
              have : leftCut row i = true := (leftCut_true row i).2 ⟨hpos, ht⟩
              exact hcut this
            exact not_lead_of_next_not_tail row (i - 1) hok (by omega) (by omega)
              (by
                have : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
                simpa [this] using hnottail)
      · by_cases hlast : i + 1 = row.length
        · exact Or.inl (by simpa [hlen] using hlast)
        · refine Or.inr ?_
          have hnext : i + 1 < row.length := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hcol0) hlast
          rw [hnew (i + 1) hnext]
          by_cases hcut : rightCut row i 1 = true
          · have : afterCell row i 1 glyph style (i + 1) = blankCell := by
              simpa using after_right row i 1 glyph style (Or.inl rfl) hcut
            rw [this]
            exact blank_not_tail
          · have hkeep : afterCell row i 1 glyph style (i + 1) = getCell row (i + 1) := by
              apply after_keep
              · omega
              · intro h; omega
              · intro h; omega
              · intro h
                have : i + 1 = i + 1 := rfl
                exact hcut h.1
            rw [hkeep]
            have hnotlead : (getCell row i).kind ≠ .lead := by
              intro hl
              have hlt : i + 1 < row.length := hnext
              have : rightCut row i 1 = true := (rightCut_true row i 1).2 ⟨by omega, by simpa using hl⟩
              exact hcut this
            exact not_tail_of_prev_not_lead row (i + 1) hok hnext (by omega)
              (by simpa using hnotlead)
    | inr hw2 =>
      subst hw2
      rw [after_at_col]
      simp
      have hnext : i + 1 < row.length := by omega
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simpa [hlen] using hnext
      · rw [hnew (i + 1) hnext, after_at_tail]
      · rw [hnew (i + 1) hnext, after_at_tail]
      · rw [hnew (i + 1) hnext, after_at_tail]
  · by_cases hit : width = 2 ∧ i = col + 1
    · have hw2 : width = 2 := hit.1
      have hiT : i = col + 1 := hit.2
      subst hw2
      subst hiT
      rw [after_at_tail]
      simp
      have : col < row.length := by omega
      rw [hnew col this, after_at_col]
      simp
    · by_cases hil : leftCut row col = true ∧ i + 1 = col
      · have hcut : leftCut row col = true := hil.1
        have hiL : i = col - 1 := by omega
        have hpos : col > 0 := ((leftCut_true row col).1 hcut).1
        subst hiL
        rw [after_left row col width glyph style hpos hcut]
        simp [blankCell]
        constructor
        · by_cases h0 : col - 1 = 0
          · exact Or.inl h0
          · refine Or.inr ?_
            have hi2 : col - 1 - 1 < row.length := by omega
            rw [hnew (col - 1 - 1) hi2]
            have hkeep : afterCell row col width glyph style (col - 1 - 1) =
                getCell row (col - 1 - 1) := by
              apply after_keep
              · omega
              · intro h; omega
              · intro h; omega
              · intro h; omega
            rw [hkeep]
            have hlead : (getCell row (col - 1)).kind = .lead := by
              have ht : (getCell row col).kind = .tail := ((leftCut_true row col).1 hcut).2
              have htail := rowOk_tail row col hok hcol0 ht
              simpa [Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)] using htail.2
            have hpos2 : col - 1 > 0 := Nat.pos_of_ne_zero h0
            exact lead_not_prev_lead row (col - 1) hok (by omega) hlead hpos2
        · have : col - 1 + 1 = col := Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
          refine Or.inr ?_
          rw [this, hnew col hcol0]
          exact after_col_not_tail row col width glyph style hw
      · by_cases hir : rightCut row col width = true ∧ i = col + width
        · have hcut : rightCut row col width = true := hir.1
          have hiR : i = col + width := hir.2
          subst hiR
          rw [after_right row col width glyph style hw hcut]
          simp [blankCell]
          constructor
          · refine Or.inr ?_
            have hprev : col + width - 1 < row.length := by
              have := ((rightCut_true row col width).1 hcut).1
              omega
            rw [hnew (col + width - 1) hprev]
            cases hw with
            | inl hw1 =>
              subst hw1
              have : col + 1 - 1 = col := by omega
              rw [this, after_at_col]
              simp
            | inr hw2 =>
              subst hw2
              have : col + 2 - 1 = col + 1 := by omega
              rw [this, after_at_tail]
              simp
          · by_cases hlast : col + width + 1 = row.length
            · exact Or.inl (by simpa [hlen] using hlast)
            · refine Or.inr ?_
              have hltR : col + width < row.length := ((rightCut_true row col width).1 hcut).1
              have hnext : col + width + 1 < row.length :=
                Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hltR) hlast
              rw [hnew (col + width + 1) hnext]
              have hkeep : afterCell row col width glyph style (col + width + 1) =
                  getCell row (col + width + 1) := by
                apply after_keep
                · omega
                · intro h; omega
                · intro h; omega
                · intro h; omega
              rw [hkeep]
              have hlead : (getCell row (col + width - 1)).kind = .lead :=
                ((rightCut_true row col width).1 hcut).2
              have htail : (getCell row (col + width)).kind = .tail := by
                have := rowOk_lead row (col + width - 1) hok (by omega) hlead
                have hadd : col + width - 1 + 1 = col + width := by omega
                simpa [hadd] using this.2.1
              exact tail_not_next_tail row (col + width) hok htail hnext
        · have hkeep_i : afterCell row col width glyph style i = getCell row i :=
            after_keep row col width glyph style i hic hit hil hir
          rw [hkeep_i]
          cases hk : (getCell row i).kind with
          | lead =>
            have hlead := rowOk_lead row i hok hi' hk
            have hnext : i + 1 < row.length := hlead.1
            have hkeepN : afterCell row col width glyph style (i + 1) = getCell row (i + 1) := by
              apply after_keep
              · intro h
                have ht : (getCell row col).kind = .tail := by
                  have : i + 1 = col := h
                  simpa [this] using hlead.2.1
                have hpos : col > 0 := by omega
                have hL : leftCut row col = true := (leftCut_true row col).2 ⟨hpos, ht⟩
                have : i = col - 1 := by omega
                exact hil ⟨hL, by omega⟩
              · intro h
                have : i = col := by omega
                exact hic this
              · intro h
                have htcol : (getCell row col).kind = .tail := ((leftCut_true row col).1 h.1).2
                have htt : (getCell row (col - 1)).kind = .tail := by
                  have : i + 1 = col - 1 := by omega
                  simpa [this] using hlead.2.1
                have hpos : col > 0 := ((leftCut_true row col).1 h.1).1
                have hnext' : col - 1 + 1 < row.length := by omega
                exact tail_not_next_tail row (col - 1) hok htt hnext' (by
                  have : col - 1 + 1 = col := Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
                  simpa [this] using htcol)
              · intro h
                have hleadR : (getCell row (col + width - 1)).kind = .lead :=
                  ((rightCut_true row col width).1 h.1).2
                have : i = col + width - 1 := by omega
                cases hw with
                | inl hw1 =>
                  subst hw1
                  have : i = col := by omega
                  exact hic this
                | inr hw2 =>
                  subst hw2
                  have : i = col + 1 := by omega
                  exact hit ⟨rfl, this⟩
            simp
            refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
            · simpa [hlen] using hnext
            · rw [hnew (i + 1) hnext, hkeepN]
              exact hlead.2.1
            · rw [hnew (i + 1) hnext, hkeepN]
              exact hlead.2.2.1
            · rw [hnew (i + 1) hnext, hkeepN]
              exact hlead.2.2.2
          | tail =>
            have htail := rowOk_tail row i hok hi' hk
            have hpos : i > 0 := htail.1
            have hiL : i - 1 < row.length := by omega
            have hkeepP : afterCell row col width glyph style (i - 1) = getCell row (i - 1) := by
              apply after_keep
              · intro h
                have hl : (getCell row col).kind = .lead := by
                  have : i - 1 = col := h
                  simpa [this] using htail.2
                cases hw with
                | inl hw1 =>
                  subst hw1
                  have hR : rightCut row col 1 = true :=
                    (rightCut_true row col 1).2 ⟨by omega, by simpa using hl⟩
                  have : i = col + 1 := by omega
                  exact hir ⟨hR, this⟩
                | inr hw2 =>
                  subst hw2
                  have : i = col + 1 := by omega
                  exact hit ⟨rfl, this⟩
              · intro h
                have hl : (getCell row (col + 1)).kind = .lead := by
                  have : i - 1 = col + 1 := h.2
                  simpa [this] using htail.2
                have hw2 : width = 2 := h.1
                have hR : rightCut row col 2 = true :=
                  (rightCut_true row col 2).2 ⟨by omega, by simpa using hl⟩
                have : i = col + 2 := by omega
                exact hir ⟨by simpa [hw2] using hR, by simpa [hw2] using this⟩
              · intro h
                have : i = col := by omega
                exact hic this
              · intro h
                have ht : (getCell row (col + width)).kind = .tail := by
                  have hleadR := rowOk_lead row (col + width - 1) hok (by omega)
                    ((rightCut_true row col width).1 h.1).2
                  have hadd : col + width - 1 + 1 = col + width := by omega
                  simpa [hadd] using hleadR.2.1
                have hl : (getCell row (col + width)).kind = .lead := by
                  have : i - 1 = col + width := h.2
                  simpa [this] using htail.2
                simp [ht] at hl
            simp
            constructor
            · omega
            · rw [hnew (i - 1) hiL, hkeepP]
              exact htail.2
          | narrow =>
            have hn := rowOk_narrow row i hok hi' hk
            simp
            constructor
            · by_cases h0 : i = 0
              · exact Or.inl h0
              · refine Or.inr ?_
                have hiL : i - 1 < row.length := by omega
                rw [hnew (i - 1) hiL]
                by_cases hpC : i - 1 = col
                · have : i = col + 1 := by omega
                  cases hw with
                  | inl hw1 =>
                    subst hw1
                    rw [hpC, after_at_col]
                    simp
                  | inr hw2 =>
                    subst hw2
                    have : i = col + 1 := this
                    exact (hit ⟨rfl, this⟩).elim
                · by_cases hpT : width = 2 ∧ i - 1 = col + 1
                  · rw [hpT.1, hpT.2, after_at_tail]
                    simp
                  · by_cases hpL : leftCut row col = true ∧ i - 1 + 1 = col
                    · have : i = col := by omega
                      exact (hic this).elim
                    · by_cases hpR : rightCut row col width = true ∧ i - 1 = col + width
                      · rw [hpR.2, after_right row col width glyph style hw hpR.1]
                        exact blank_not_lead
                      · have hkeepP := after_keep row col width glyph style (i - 1) hpC hpT hpL hpR
                        rw [hkeepP]
                        have : i = 0 ∨ (getCell row (i - 1)).kind ≠ .lead := hn.1
                        cases this with
                        | inl hz => cases h0 hz
                        | inr hnl => exact hnl
            · by_cases hlast : i + 1 = row.length
              · exact Or.inl (by simpa [hlen] using hlast)
              · refine Or.inr ?_
                have hnext : i + 1 < row.length :=
                  Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hi') hlast
                rw [hnew (i + 1) hnext]
                by_cases hnC : i + 1 = col
                · rw [hnC]
                  exact after_col_not_tail row col width glyph style hw
                · by_cases hnT : width = 2 ∧ i + 1 = col + 1
                  · have : i = col := by omega
                    exact (hic this).elim
                  · by_cases hnL : leftCut row col = true ∧ i + 1 + 1 = col
                    · rw [show i + 1 = col - 1 by omega, after_left row col width glyph style
                        (((leftCut_true row col).1 hnL.1).1) hnL.1]
                      exact blank_not_tail
                    · by_cases hnR : rightCut row col width = true ∧ i + 1 = col + width
                      · have hlead : (getCell row i).kind = .lead := by
                          have : i = col + width - 1 := by omega
                          simpa [this] using ((rightCut_true row col width).1 hnR.1).2
                        simp [hk] at hlead
                      · have hkeepN := after_keep row col width glyph style (i + 1) hnC hnT hnL hnR
                        rw [hkeepN]
                        have : i + 1 = row.length ∨ (getCell row (i + 1)).kind ≠ .tail := hn.2
                        cases this with
                        | inl hz => cases hlast hz
                        | inr hnt => exact hnt

theorem rowSafe_get (tables : Tables) (row : Row) (i : Nat)
    (h : rowSafe tables row = true) (hi : i < row.length) :
    cellOk tables (getCell row i) = true := by
  have hmem : getCell row i ∈ row := by
    rw [getCell_lt row i hi]
    exact List.getElem_mem hi
  exact (List.all_eq_true.mp h) _ hmem

theorem rowSafe_of_get (tables : Tables) (row : Row)
    (h : ∀ i, i < row.length → cellOk tables (getCell row i) = true) :
    rowSafe tables row = true := by
  simp [rowSafe, List.all_eq_true]
  intro cell hmem
  obtain ⟨i, hi, hcell⟩ := List.mem_iff_getElem.mp hmem
  have := h i hi
  rw [getCell_lt row i hi, hcell] at this
  exact this

theorem cellOk_tail (tables : Tables) (style : Nat) (h : style < tables.styles.length) :
    cellOk tables { glyph := 0, style, kind := .tail } = true := by
  simp [cellOk, h]

theorem cellOk_space (tables : Tables) (style : Nat) (h : style < tables.styles.length) :
    cellOk tables { glyph := 32, style, kind := .narrow } = true := by
  have hs : ¬ style ≥ tables.styles.length := Nat.not_le_of_lt h
  unfold cellOk
  simp [hs, glyphText_space, clusterWidth_space,
    Hemoterm.Grapheme.singleCluster_singleton, Hemoterm.Grapheme.writesContinue_singleton,
    normalize_space, putWidth_space, cellWidthOf]
  decide

theorem internStyle_clusters (tables : Tables) (style : Style) :
    (internStyle tables style).1.clusters = tables.clusters := by
  unfold internStyle
  split <;> rfl

theorem internStyle_ix (tables : Tables) (style : Style) :
    (internStyle tables style).2 < (internStyle tables style).1.styles.length := by
  unfold internStyle
  split
  · rename_i i hi
    exact (List.findIdx?_eq_some_iff_getElem.mp hi).1
  · simp

theorem internStyle_grow (tables : Tables) (style : Style) :
    ∃ extra, (internStyle tables style).1.styles = tables.styles ++ extra := by
  unfold internStyle
  split
  · exact ⟨[], by simp⟩
  · exact ⟨[style], rfl⟩

theorem internCluster_grow (tables : Tables) (cluster : String) :
    ∃ extra, (internCluster tables cluster).1.clusters = tables.clusters ++ extra := by
  unfold internCluster
  split
  · exact ⟨[], by simp⟩
  · split
    · exact ⟨[], by simp⟩
    · exact ⟨[cluster], rfl⟩

theorem getElem?_append_left {α : Type} (xs ys : List α) (i : Nat) (h : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? :=
  List.getElem?_append_left h

theorem glyphText_grow (old new : Tables) (glyph : Nat)
    (hc : ∃ extra, new.clusters = old.clusters ++ extra)
    (h : (glyphText old glyph).isSome = true) :
    glyphText new glyph = glyphText old glyph := by
  obtain ⟨extra, hc⟩ := hc
  unfold glyphText
  by_cases hg : glyph ≥ clusterBit
  · simp [hg]
    cases hget : old.clusters[glyph - clusterBit]? with
    | none => simp [glyphText, hg, hget] at h
    | some text =>
      have hi : glyph - clusterBit < old.clusters.length :=
        (List.getElem?_eq_some_iff.mp hget).1
      rw [hc, getElem?_append_left _ _ _ hi, hget]
  · simp [hg]

theorem glyphChars_lt (tables : Tables) (glyph : Nat) (h : ¬ glyph ≥ clusterBit) :
    glyphChars tables glyph = [Char.ofNat glyph] := by
  simp [glyphChars, h]

theorem glyphChars_grow (old new : Tables) (glyph : Nat)
    (hc : ∃ extra, new.clusters = old.clusters ++ extra)
    (h : (glyphText old glyph).isSome = true) :
    glyphChars new glyph = glyphChars old glyph := by
  obtain ⟨extra, hc⟩ := hc
  unfold glyphChars
  by_cases hg : glyph ≥ clusterBit
  · simp [hg]
    cases hget : old.clusters[glyph - clusterBit]? with
    | none =>
      simp [glyphText, hg, hget] at h
    | some text =>
      have hi : glyph - clusterBit < old.clusters.length :=
        (List.getElem?_eq_some_iff.mp hget).1
      rw [hc, getElem?_append_left _ _ _ hi, hget]
  · simp [hg]

theorem glyphChars_grow_cell (old new : Tables) (cell : Cell)
    (hc : ∃ extra, new.clusters = old.clusters ++ extra)
    (h : cellOk old cell = true) :
    glyphChars new cell.glyph = glyphChars old cell.glyph := by
  by_cases ht : cell.kind = .tail
  · have hg : cell.glyph = 0 := by
      unfold cellOk at h
      simp [ht] at h
      exact h.1
    have hlt : ¬ cell.glyph ≥ clusterBit := by
      simp [hg, clusterBit]
    rw [glyphChars_lt new cell.glyph hlt, glyphChars_lt old cell.glyph hlt]
  · have hsome : (glyphText old cell.glyph).isSome = true := by
      unfold cellOk at h
      simp [ht] at h
      cases hg : glyphText old cell.glyph with
      | none => simp [hg] at h
      | some text => simp
    exact glyphChars_grow old new cell.glyph hc hsome

theorem cellLead_grow (old new : Tables) (cell : Cell)
    (hc : ∃ extra, new.clusters = old.clusters ++ extra)
    (h : cellOk old cell = true) :
    cellLead new cell = cellLead old cell := by
  simp [cellLead, glyphChars_grow_cell old new cell hc h]

theorem breaksFrom_grow (old new : Tables) (prev next : Cell)
    (hc : ∃ extra, new.clusters = old.clusters ++ extra)
    (hp : cellOk old prev = true) (hn : cellOk old next = true) :
    breaksFrom new prev next = breaksFrom old prev next := by
  simp [breaksFrom, glyphChars_grow_cell old new prev hc hp, cellLead_grow old new next hc hn]

theorem cellOk_grow (old new : Tables) (cell : Cell)
    (hs : ∃ extra, new.styles = old.styles ++ extra)
    (hc : ∃ extra, new.clusters = old.clusters ++ extra)
    (h : cellOk old cell = true) :
    cellOk new cell = true := by
  obtain ⟨extraS, hs⟩ := hs
  have hlen : old.styles.length ≤ new.styles.length := by simp [hs]
  by_cases ht : cell.kind = .tail
  · unfold cellOk at h ⊢
    simp [ht] at h ⊢
    omega
  · have hlt : cell.style < old.styles.length := by
      cases Nat.lt_or_ge cell.style old.styles.length with
      | inl hlt => exact hlt
      | inr hge =>
        unfold cellOk at h
        simp [ht, hge] at h
    have hltNew : cell.style < new.styles.length := Nat.lt_of_lt_of_le hlt hlen
    unfold cellOk at h ⊢
    simp [ht, Nat.not_le_of_lt hlt] at h
    simp [ht, Nat.not_le_of_lt hltNew]
    have hsome : (glyphText old cell.glyph).isSome = true := by
      cases hg : glyphText old cell.glyph with
      | none => simp [hg] at h
      | some text => simp
    rw [glyphText_grow old new cell.glyph hc hsome]
    exact h

theorem rowSafe_grow (old new : Tables) (row : Row)
    (hs : ∃ extra, new.styles = old.styles ++ extra)
    (hc : ∃ extra, new.clusters = old.clusters ++ extra)
    (h : rowSafe old row = true) :
    rowSafe new row = true := by
  apply rowSafe_of_get
  intro i hi
  exact cellOk_grow old new _ hs hc (rowSafe_get old row i h hi)

theorem rowBreakWalk_grow (old new : Tables) (row : Row) (prev : Option Cell) (i : Nat)
    (hc : ∃ extra, new.clusters = old.clusters ++ extra)
    (hsafe : rowSafe old row = true)
    (hprev : ∀ p, prev = some p → cellOk old p = true) :
    rowBreakWalk new row prev i = rowBreakWalk old row prev i := by
  suffices ∀ n i prev,
      row.length - i = n →
        (∀ p, prev = some p → cellOk old p = true) →
          rowBreakWalk new row prev i = rowBreakWalk old row prev i by
    exact this (row.length - i) i prev rfl hprev
  intro n
  induction n with
  | zero =>
    intro i prev hlen _
    have hi : i ≥ row.length := by omega
    unfold rowBreakWalk
    simp [hi]
  | succ n ih =>
    intro i prev hlen hprev
    unfold rowBreakWalk
    by_cases hi : i ≥ row.length
    · simp [hi]
    · simp [hi]
      have hi' : i < row.length := Nat.lt_of_not_ge hi
      have hcell := rowSafe_get old row i hsafe hi'
      have hnext : row.length - (i + 1) = n := by omega
      by_cases ht : (getCell row i).kind = .tail
      · simp [ht]
        exact ih (i + 1) prev hnext hprev
      · simp [ht]
        cases prev with
        | none =>
          exact ih (i + 1) (some (getCell row i)) hnext
            (fun p hp => by cases hp; exact hcell)
        | some p =>
          have hp := hprev p rfl
          simp
          rw [breaksFrom_grow old new p (getCell row i) hc hp hcell]
          cases breaksFrom old p (getCell row i) with
          | false => simp
          | true =>
            simp
            exact ih (i + 1) (some (getCell row i)) hnext
              (fun q hq => by cases hq; exact hcell)

theorem rowBreakOk_grow (old new : Tables) (row : Row)
    (hc : ∃ extra, new.clusters = old.clusters ++ extra)
    (hsafe : rowSafe old row = true)
    (h : rowBreakOk old row = true) :
    rowBreakOk new row = true := by
  unfold rowBreakOk at h ⊢
  rw [rowBreakWalk_grow old new row none 0 hc hsafe (fun _ hp => by cases hp)]
  exact h

theorem internCluster_cellOk (tables : Tables) (text : String) (styleIx : Nat) (kind : Kind)
    (hsafe : text.toList.all (fun c => !unsafeScalar c) = true)
    (hstyle : styleIx < tables.styles.length)
    (hkind : kind ≠ .tail)
    (hwidth : clusterWidth text ≠ 0)
    (hsingle : text.toList.length = 1 ∨ Hemoterm.Grapheme.singleCluster text.toList = true)
    (hcont : Hemoterm.Grapheme.writesContinue text.toList = true)
    (hnorm : normalize text = text)
    (hkindw : putWidth text = cellWidthOf { glyph := 0, style := styleIx, kind }) :
    cellOk (internCluster tables text).1
      { glyph := (internCluster tables text).2, style := styleIx, kind } = true := by
  have hsingle' := singleCluster_of_hsingle text hsingle
  unfold internCluster
  cases ht : text.toList with
  | nil =>
    simp [Hemoterm.Grapheme.singleCluster, ht] at hsingle'
  | cons c rest =>
    cases rest with
    | nil =>
      simp
      have htext : text = String.singleton c := by
        apply String.ext
        simpa using ht
      have hstyle'' : ¬ styleIx ≥ tables.styles.length := Nat.not_le_of_lt hstyle
      rw [htext] at hsafe hwidth hcont hnorm hkindw
      unfold cellOk
      simp [hkind, hstyle'', glyphText_scalar, hwidth, hnorm, hkindw, cellWidthOf,
        Hemoterm.Grapheme.singleCluster_singleton, Hemoterm.Grapheme.writesContinue_singleton]
      have hcMem : c ∈ (String.singleton c).toList := by simp
      simpa using (List.all_eq_true.mp hsafe) c hcMem
    | cons d rest' =>
      simp
      split
      · rename_i i hi
        have hi' : i < tables.clusters.length := (List.findIdx?_eq_some_iff_getElem.mp hi).1
        have hget : tables.clusters[i]? = some text := by
          have := (List.findIdx?_eq_some_iff_getElem.mp hi).2.1
          simp [List.getElem?_eq_getElem hi']
          exact beq_iff_eq.mp this
        have hge : clusterBit + i ≥ clusterBit := Nat.le_add_right _ _
        have hglyph : glyphText tables (clusterBit + i) = some text := by
          simp [glyphText, hge, hget]
        have hstyle'' : ¬ styleIx ≥ tables.styles.length := Nat.not_le_of_lt hstyle
        unfold cellOk
        simp [hkind, hstyle'', hglyph, hsafe, hwidth, hsingle', hcont, hnorm, hkindw, cellWidthOf]
      · have hge : clusterBit + tables.clusters.length ≥ clusterBit := Nat.le_add_right _ _
        have hglyph :
            glyphText { tables with clusters := tables.clusters ++ [text] }
              (clusterBit + tables.clusters.length) = some text := by
          simp [glyphText, hge]
        have hstyle'' : ¬ styleIx ≥ tables.styles.length := Nat.not_le_of_lt hstyle
        unfold cellOk
        simp [hkind, hstyle'', hglyph, hsafe, hwidth, hsingle', hcont, hnorm, hkindw, cellWidthOf]

theorem rowSafe_writeGlyph (tables : Tables) (row : Row) (col width glyph style : Nat)
    (hsafe : rowSafe tables row = true)
    (hstyles : tables.styles.length ≥ 1)
    (hw : width = 1 ∨ width = 2)
    (hcol : col + width ≤ row.length)
    (hcell : cellOk tables { glyph, style, kind := if width = 2 then .lead else .narrow } = true)
    (hstyle : style < tables.styles.length) :
    rowSafe tables (writeGlyph row col width glyph style) = true := by
  have hlen := writeGlyph_length row col width glyph style
  apply rowSafe_of_get
  intro i hi
  have hi' : i < row.length := by simpa [hlen] using hi
  rw [getCell_after row col width glyph style i hi' hw hcol]
  by_cases hic : i = col
  · subst hic
    rw [after_at_col]
    exact hcell
  · by_cases hit : width = 2 ∧ i = col + 1
    · rw [hit.1, hit.2, after_at_tail]
      exact cellOk_tail tables style hstyle
    · by_cases hil : leftCut row col = true ∧ i + 1 = col
      · have hpos : col > 0 := ((leftCut_true row col).1 hil.1).1
        have : i = col - 1 := by omega
        subst this
        rw [after_left row col width glyph style hpos hil.1]
        exact blank_cell_ok tables hstyles
      · by_cases hir : rightCut row col width = true ∧ i = col + width
        · rw [hir.2, after_right row col width glyph style hw hir.1]
          exact blank_cell_ok tables hstyles
        · rw [after_keep row col width glyph style i hic hit hil hir]
          exact rowSafe_get tables row i hsafe hi'

theorem getD_setRow_eq (rows : List Row) (i : Nat) (row : Row) (h : i < rows.length) :
    (setRow rows i row).getD i [] = row := by
  induction rows generalizing i with
  | nil => cases h
  | cons head rest ih =>
    cases i with
    | zero => simp [setRow]
    | succ i =>
      simp [setRow, List.getD]
      exact ih i (Nat.succ_lt_succ_iff.mp h)

theorem getD_setRow_ne (rows : List Row) (i j : Nat) (row : Row) (h : i ≠ j) :
    (setRow rows i row).getD j [] = rows.getD j [] := by
  induction rows generalizing i j with
  | nil => simp [setRow]
  | cons head rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => cases h rfl
      | succ j => simp [setRow, List.getD]
    | succ i =>
      cases j with
      | zero => simp [setRow, List.getD]
      | succ j =>
        simp [setRow, List.getD]
        exact ih i j (fun eq => h (congrArg Nat.succ eq))

theorem wf_unpack (tables : Tables) (grid : Grid) (h : Grid.wf tables grid = true) :
    grid.size.rows ≥ 1 ∧ grid.size.cols ≥ 1 ∧ grid.size.rows ≤ 512 ∧ grid.size.cols ≤ 1024 ∧
      grid.cells.length = grid.size.rows ∧
      (∀ row ∈ grid.cells,
        row.length = grid.size.cols ∧ rowOk row = true ∧ rowSafe tables row = true ∧
          rowBreakOk tables row = true) ∧
      tables.styles.length ≥ 1 ∧ tables.styles[0]? = some defaultStyle := by
  unfold Grid.wf at h
  simp [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, ?_, h.1.2, h.2⟩
  intro row hmem
  have hr := h.1.1.2 row hmem
  exact ⟨hr.1.1.1, hr.1.1.2, hr.1.2, hr.2⟩

theorem wf_pack (tables : Tables) (grid : Grid)
    (hrows : grid.size.rows ≥ 1) (hcols : grid.size.cols ≥ 1)
    (hrows' : grid.size.rows ≤ 512) (hcols' : grid.size.cols ≤ 1024)
    (hlen : grid.cells.length = grid.size.rows)
    (hrowsOk : ∀ row ∈ grid.cells,
      row.length = grid.size.cols ∧ rowOk row = true ∧ rowSafe tables row = true ∧
        rowBreakOk tables row = true)
    (hstyles : tables.styles.length ≥ 1)
    (h0 : tables.styles[0]? = some defaultStyle) :
    Grid.wf tables grid = true := by
  unfold Grid.wf
  simp [Bool.and_eq_true, List.all_eq_true, hrows, hcols, hrows', hcols', hlen, hstyles]
  constructor
  · intro row hmem
    have hr := hrowsOk row hmem
    exact ⟨⟨⟨hr.1, hr.2.1⟩, hr.2.2.1⟩, hr.2.2.2⟩
  · simp [h0]

theorem Grid.wf_grow (old new : Tables) (grid : Grid)
    (hs : ∃ extra, new.styles = old.styles ++ extra)
    (hc : ∃ extra, new.clusters = old.clusters ++ extra)
    (h0 : new.styles[0]? = some defaultStyle)
    (h : Grid.wf old grid = true) :
    Grid.wf new grid = true := by
  have hp := wf_unpack old grid h
  apply wf_pack new grid hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
  · intro row hmem
    have hr := hp.2.2.2.2.2.1 row hmem
    exact ⟨hr.1, hr.2.1, rowSafe_grow old new row hs hc hr.2.2.1,
      rowBreakOk_grow old new row hc hr.2.2.1 hr.2.2.2⟩
  · obtain ⟨extra, hs'⟩ := hs
    have : old.styles.length ≥ 1 := hp.2.2.2.2.2.2.1
    simp [hs']
    omega
  · exact h0

theorem internStyle_wf (tables : Tables) (grid : Grid) (style : Style)
    (h : Grid.wf tables grid = true) :
    Grid.wf (internStyle tables style).1 grid = true := by
  have hp := wf_unpack tables grid h
  apply Grid.wf_grow tables (internStyle tables style).1 grid
  · exact internStyle_grow tables style
  · exact ⟨[], by simp [internStyle_clusters]⟩
  · exact internStyle_default tables style hp.2.2.2.2.2.2.2
  · exact h

theorem internCluster_wf (tables : Tables) (grid : Grid) (cluster : String)
    (h : Grid.wf tables grid = true) :
    Grid.wf (internCluster tables cluster).1 grid = true := by
  have hp := wf_unpack tables grid h
  apply Grid.wf_grow tables (internCluster tables cluster).1 grid
  · exact ⟨[], by simp [internCluster_styles]⟩
  · exact internCluster_grow tables cluster
  · simpa [internCluster_styles] using hp.2.2.2.2.2.2.2
  · exact h

theorem getElem_setRow_eq (rows : List Row) (i : Nat) (row : Row) (hi : i < rows.length) :
    (setRow rows i row)[i]'(by simpa [setRow_length] using hi) = row := by
  induction rows generalizing i with
  | nil => cases hi
  | cons head rest ih =>
    cases i with
    | zero => simp [setRow]
    | succ i =>
      simp [setRow]
      exact ih i (Nat.succ_lt_succ_iff.mp hi)

theorem getElem_setRow_ne (rows : List Row) (i j : Nat) (row : Row)
    (hj : j < rows.length) (h : i ≠ j) :
    (setRow rows i row)[j]'(by simpa [setRow_length] using hj) = rows[j] := by
  induction rows generalizing i j with
  | nil => cases hj
  | cons head rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => cases h rfl
      | succ j => simp [setRow]
    | succ i =>
      cases j with
      | zero => simp [setRow]
      | succ j =>
        simp [setRow]
        exact ih i j (Nat.succ_lt_succ_iff.mp hj) (fun eq => h (congrArg Nat.succ eq))

theorem cells_getD_length_wf (tables : Tables) (grid : Grid) (row : Nat)
    (hwf : Grid.wf tables grid = true) (hr : row < grid.size.rows) :
    (grid.cells.getD row []).length = grid.size.cols := by
  have hp := wf_unpack tables grid hwf
  have hlen : grid.cells.length = grid.size.rows := hp.2.2.2.2.1
  have hrow : row < grid.cells.length := by omega
  have hmem : grid.cells[row] ∈ grid.cells := List.getElem_mem hrow
  have hrowOk := hp.2.2.2.2.2.1 _ hmem
  simp [List.getD, hrow]
  exact hrowOk.1

theorem writeAt_getD (grid : Grid) (row col width glyph style : Nat)
    (hrow : row < grid.cells.length) :
    (writeAt grid row col width glyph style).cells.getD row [] =
      match grid.cells.getD row [] with
      | [] => []
      | cells => writeGlyph cells col width glyph style := by
  unfold writeAt
  cases hcells : grid.cells.getD row [] with
  | nil =>
    simpa [List.getD] using hcells
  | cons head rest =>
    simp
    exact getD_setRow_eq grid.cells row _ hrow

theorem writeAt_wf (tables : Tables) (grid : Grid) (row col width glyph style : Nat)
    (h : Grid.wf tables grid = true)
    (hrow : row < grid.size.rows)
    (hw : width = 1 ∨ width = 2)
    (hcol : col + width ≤ grid.size.cols)
    (hcell : cellOk tables { glyph, style, kind := if width = 2 then .lead else .narrow } = true)
    (hstyle : style < tables.styles.length)
    (hbreak : rowBreakOk tables (writeGlyph (grid.cells.getD row []) col width glyph style) = true) :
    Grid.wf tables (writeAt grid row col width glyph style) = true := by
  have hp := wf_unpack tables grid h
  have hlen : grid.cells.length = grid.size.rows := hp.2.2.2.2.1
  have hrow' : row < grid.cells.length := by omega
  have hmem : grid.cells[row] ∈ grid.cells := List.getElem_mem hrow'
  have hr := hp.2.2.2.2.2.1 _ hmem
  have hget : grid.cells.getD row [] = grid.cells[row] := by simp [List.getD, hrow']
  have hne : grid.cells[row] ≠ [] := by
    intro hempty
    have : grid.cells[row].length = 0 := by simp [hempty]
    have : grid.size.cols ≥ 1 := hp.2.1
    omega
  unfold writeAt
  cases hg : grid.cells.getD row [] with
  | nil =>
    have : grid.cells[row] = [] := by rw [← hget, hg]
    exact (hne this).elim
  | cons head rest =>
    have hcells : grid.cells[row] = head :: rest := by rw [← hget, hg]
    have hok : rowOk (head :: rest) = true := by simpa [hcells] using hr.2.1
    have hsafe : rowSafe tables (head :: rest) = true := by simpa [hcells] using hr.2.2.1
    have hlenRow : (head :: rest).length = grid.size.cols := by simpa [hcells] using hr.1
    have hcol' : col + width ≤ (head :: rest).length := by omega
    have hbreak' : rowBreakOk tables (writeGlyph (head :: rest) col width glyph style) = true := by
      rw [← hg]
      exact hbreak
    apply wf_pack tables { grid with cells := setRow grid.cells row (writeGlyph (head :: rest) col width glyph style) }
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2.1
    · exact hp.2.2.2.1
    · simp [setRow_length, hlen]
    · intro r hmem'
      obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hmem'
      have hi' : i < grid.cells.length := by simpa [setRow_length] using hi
      by_cases hirow : i = row
      · subst hirow
        have : r = writeGlyph (head :: rest) col width glyph style := by
          rw [← hri]
          exact getElem_setRow_eq grid.cells i _ hrow'
        subst this
        refine ⟨?_, writeGlyph_ok _ _ _ _ _ hok hw hcol', ?_, hbreak'⟩
        · simp [writeGlyph_length, hlenRow]
        · exact rowSafe_writeGlyph tables (head :: rest) col width glyph style hsafe hp.2.2.2.2.2.2.1 hw hcol' hcell hstyle
      · have : r = grid.cells[i] := by
          rw [← hri]
          exact getElem_setRow_ne grid.cells row i _ hi' (Ne.symm hirow)
        subst this
        exact hp.2.2.2.2.2.1 _ (List.getElem_mem hi')
    · exact hp.2.2.2.2.2.2.1
    · exact hp.2.2.2.2.2.2.2

theorem writeAt_tables (grid : Grid) (row col width glyph style : Nat) :
    (writeAt grid row col width glyph style).size = grid.size := by
  unfold writeAt
  split <;> rfl

theorem blankWide_length (row : Row) (i : Nat) :
    (blankWide row i).length = row.length := by
  unfold blankWide
  split
  · rfl
  · exact writeGlyph_length row i 1 32 0

theorem blankWide_ok (row : Row) (i : Nat) (hok : rowOk row = true) :
    rowOk (blankWide row i) = true := by
  unfold blankWide
  split
  · exact hok
  · rename_i hi
    have hcol : i + 1 ≤ row.length := Nat.succ_le_of_lt (Nat.lt_of_not_ge hi)
    exact writeGlyph_ok row i 1 32 0 hok (Or.inl rfl) hcol

theorem blankWide_safe (tables : Tables) (row : Row) (i : Nat)
    (hsafe : rowSafe tables row = true) (hstyles : tables.styles.length ≥ 1) :
    rowSafe tables (blankWide row i) = true := by
  unfold blankWide
  split
  · exact hsafe
  · rename_i hi
    have hcol : i + 1 ≤ row.length := Nat.succ_le_of_lt (Nat.lt_of_not_ge hi)
    have hstyle : 0 < tables.styles.length := hstyles
    exact rowSafe_writeGlyph tables row i 1 32 0 hsafe hstyles (Or.inl rfl) hcol
      (blank_cell_ok tables hstyles) hstyle

theorem repairBreakFuel_length (tables : Tables) (row : Row) (fuel i : Nat) :
    (repairBreakFuel tables row fuel i).length = row.length := by
  induction fuel generalizing row i with
  | zero => rfl
  | succ fuel ih =>
    unfold repairBreakFuel
    split
    · rfl
    · split
      · exact ih row (i + 1)
      · split
        · exact ih row (i + 1)
        · split
          · exact ih row (i + 1)
          · split
            · rw [ih, blankWide_length]
            · rw [ih, blankWide_length]

theorem repairBreakFuel_ok (tables : Tables) (row : Row) (fuel i : Nat)
    (hok : rowOk row = true) :
    rowOk (repairBreakFuel tables row fuel i) = true := by
  induction fuel generalizing row i with
  | zero => exact hok
  | succ fuel ih =>
    unfold repairBreakFuel
    split
    · exact hok
    · split
      · exact ih row (i + 1) hok
      · split
        · exact ih row (i + 1) hok
        · split
          · exact ih row (i + 1) hok
          · split
            · exact ih (blankWide row _) i (blankWide_ok row _ hok)
            · exact ih (blankWide row i) (i + 1) (blankWide_ok row i hok)

theorem repairBreakFuel_safe (tables : Tables) (row : Row) (fuel i : Nat)
    (hsafe : rowSafe tables row = true) (hstyles : tables.styles.length ≥ 1) :
    rowSafe tables (repairBreakFuel tables row fuel i) = true := by
  induction fuel generalizing row i with
  | zero => exact hsafe
  | succ fuel ih =>
    unfold repairBreakFuel
    split
    · exact hsafe
    · split
      · exact ih row (i + 1) hsafe
      · split
        · exact ih row (i + 1) hsafe
        · split
          · exact ih row (i + 1) hsafe
          · split
            · exact ih (blankWide row _) i (blankWide_safe tables row _ hsafe hstyles)
            · exact ih (blankWide row i) (i + 1) (blankWide_safe tables row i hsafe hstyles)

theorem repairBreaks_length (tables : Tables) (row : Row) :
    (repairBreaks tables row).length = row.length :=
  repairBreakFuel_length tables row (2 * row.length + 1) 0

theorem repairBreaks_ok (tables : Tables) (row : Row) (hok : rowOk row = true) :
    rowOk (repairBreaks tables row) = true :=
  repairBreakFuel_ok tables row (2 * row.length + 1) 0 hok

theorem repairBreaks_safe (tables : Tables) (row : Row)
    (hsafe : rowSafe tables row = true) (hstyles : tables.styles.length ≥ 1) :
    rowSafe tables (repairBreaks tables row) = true :=
  repairBreakFuel_safe tables row (2 * row.length + 1) 0 hsafe hstyles

theorem repairAt_size (grid : Grid) (tables : Tables) (row : Nat) :
    (repairAt grid tables row).size = grid.size := by
  unfold repairAt
  split <;> rfl

theorem repairAt_getD (grid : Grid) (tables : Tables) (row : Nat)
    (hrow : row < grid.cells.length) :
    (repairAt grid tables row).cells.getD row [] =
      match grid.cells.getD row [] with
      | [] => []
      | cells => repairBreaks tables cells := by
  unfold repairAt
  cases hcells : grid.cells.getD row [] with
  | nil =>
    simpa [List.getD] using hcells
  | cons head rest =>
    simp
    exact getD_setRow_eq grid.cells row _ hrow

theorem writeAt_ready (tables : Tables) (grid : Grid) (row col width glyph style : Nat)
    (h : Grid.wf tables grid = true)
    (hrow : row < grid.size.rows)
    (hw : width = 1 ∨ width = 2)
    (hcol : col + width ≤ grid.size.cols)
    (hcell : cellOk tables { glyph, style, kind := if width = 2 then .lead else .narrow } = true)
    (hstyle : style < tables.styles.length) :
    (writeAt grid row col width glyph style).size = grid.size ∧
      (writeAt grid row col width glyph style).cells.length = grid.size.rows ∧
      (∀ r ∈ (writeAt grid row col width glyph style).cells,
        r.length = grid.size.cols ∧ rowOk r = true ∧ rowSafe tables r = true) ∧
      (∀ i, i ≠ row → i < grid.cells.length →
        rowBreakOk tables ((writeAt grid row col width glyph style).cells.getD i []) = true) ∧
      (writeAt grid row col width glyph style).cells.getD row [] =
        (match grid.cells.getD row [] with
          | [] => []
          | cells => writeGlyph cells col width glyph style) ∧
      tables.styles.length ≥ 1 ∧ tables.styles[0]? = some defaultStyle ∧
      grid.size.rows ≥ 1 ∧ grid.size.cols ≥ 1 ∧ grid.size.rows ≤ 512 ∧ grid.size.cols ≤ 1024 := by
  have hp := wf_unpack tables grid h
  have hlen : grid.cells.length = grid.size.rows := hp.2.2.2.2.1
  have hrow' : row < grid.cells.length := by omega
  have hmem : grid.cells[row] ∈ grid.cells := List.getElem_mem hrow'
  have hr := hp.2.2.2.2.2.1 _ hmem
  have hget : grid.cells.getD row [] = grid.cells[row] := by simp [List.getD, hrow']
  have hne : grid.cells[row] ≠ [] := by
    intro hempty
    have : grid.cells[row].length = 0 := by simp [hempty]
    have : grid.size.cols ≥ 1 := hp.2.1
    omega
  cases hg : grid.cells.getD row [] with
  | nil =>
    have : grid.cells[row] = [] := by rw [← hget, hg]
    exact (hne this).elim
  | cons head rest =>
    have hcells : grid.cells[row] = head :: rest := by rw [← hget, hg]
    have hok : rowOk (head :: rest) = true := by simpa [hcells] using hr.2.1
    have hsafe : rowSafe tables (head :: rest) = true := by simpa [hcells] using hr.2.2.1
    have hlenRow : (head :: rest).length = grid.size.cols := by simpa [hcells] using hr.1
    have hcol' : col + width ≤ (head :: rest).length := by omega
    have hwrite : writeAt grid row col width glyph style =
        { grid with cells := setRow grid.cells row (writeGlyph (head :: rest) col width glyph style) } := by
      unfold writeAt
      rw [hg]
    refine ⟨writeAt_tables grid row col width glyph style, ?_, ?_, ?_, ?_,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
    · simp [hwrite, setRow_length, hlen]
    · intro r hmem'
      rw [hwrite] at hmem'
      obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hmem'
      have hi' : i < grid.cells.length := by simpa [setRow_length] using hi
      by_cases hirow : i = row
      · have : r = writeGlyph (head :: rest) col width glyph style := by
          rw [← hri]
          cases hirow
          exact getElem_setRow_eq grid.cells row _ hrow'
        subst this
        refine ⟨?_, writeGlyph_ok _ _ _ _ _ hok hw hcol', ?_⟩
        · simp [writeGlyph_length, hlenRow]
        · exact rowSafe_writeGlyph tables (head :: rest) col width glyph style hsafe
            hp.2.2.2.2.2.2.1 hw hcol' hcell hstyle
      · have : r = grid.cells[i] := by
          rw [← hri]
          exact getElem_setRow_ne grid.cells row i _ hi' (Ne.symm hirow)
        subst this
        have hr' := hp.2.2.2.2.2.1 _ (List.getElem_mem hi')
        exact ⟨hr'.1, hr'.2.1, hr'.2.2.1⟩
    · intro i hi hlt
      have hsame :
          (writeAt grid row col width glyph style).cells.getD i [] = grid.cells.getD i [] := by
        rw [hwrite]
        exact getD_setRow_ne grid.cells row i _ (Ne.symm hi)
      rw [hsame]
      have hmemi : grid.cells[i] ∈ grid.cells := List.getElem_mem hlt
      have := (hp.2.2.2.2.2.1 _ hmemi).2.2.2
      simpa [List.getD, hlt] using this
    · have hgetD := writeAt_getD grid row col width glyph style hrow'
      rw [hg] at hgetD
      exact hgetD

theorem repairAt_wf (tables : Tables) (grid : Grid) (row : Nat)
    (hrows : grid.size.rows ≥ 1) (hcols : grid.size.cols ≥ 1)
    (hrows' : grid.size.rows ≤ 512) (hcols' : grid.size.cols ≤ 1024)
    (hlen : grid.cells.length = grid.size.rows)
    (hready : ∀ r ∈ grid.cells, r.length = grid.size.cols ∧ rowOk r = true ∧ rowSafe tables r = true)
    (hother : ∀ i, i ≠ row → i < grid.cells.length → rowBreakOk tables (grid.cells.getD i []) = true)
    (hrow : row < grid.cells.length)
    (hne : grid.cells.getD row [] ≠ [])
    (hbreak : rowBreakOk tables (repairBreaks tables (grid.cells.getD row [])) = true)
    (hstyles : tables.styles.length ≥ 1)
    (h0 : tables.styles[0]? = some defaultStyle) :
    Grid.wf tables (repairAt grid tables row) = true := by
  have hmem : grid.cells[row] ∈ grid.cells := List.getElem_mem hrow
  have hr := hready _ hmem
  have hget : grid.cells.getD row [] = grid.cells[row] := by simp [List.getD, hrow]
  cases hg : grid.cells.getD row [] with
  | nil => exact (hne hg).elim
  | cons head rest =>
    have hcells : grid.cells[row] = head :: rest := by rw [← hget, hg]
    have hok : rowOk (head :: rest) = true := by simpa [hcells] using hr.2.1
    have hsafe : rowSafe tables (head :: rest) = true := by simpa [hcells] using hr.2.2
    have hlenRow : (head :: rest).length = grid.size.cols := by simpa [hcells] using hr.1
    have hrepair : repairAt grid tables row =
        { grid with cells := setRow grid.cells row (repairBreaks tables (head :: rest)) } := by
      unfold repairAt
      rw [hg]
    apply wf_pack tables (repairAt grid tables row)
    · simpa [repairAt_size] using hrows
    · simpa [repairAt_size] using hcols
    · simpa [repairAt_size] using hrows'
    · simpa [repairAt_size] using hcols'
    · simp [hrepair, setRow_length, hlen]
    · intro r hmem'
      rw [hrepair] at hmem'
      obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hmem'
      have hi' : i < grid.cells.length := by simpa [setRow_length] using hi
      by_cases hirow : i = row
      · have : r = repairBreaks tables (head :: rest) := by
          rw [← hri]
          cases hirow
          exact getElem_setRow_eq grid.cells row _ hrow
        subst this
        refine ⟨?_, repairBreaks_ok tables _ hok, repairBreaks_safe tables _ hsafe hstyles, ?_⟩
        · simp [repairBreaks_length, hlenRow, repairAt_size]
        · rw [hg] at hbreak
          exact hbreak
      · have : r = grid.cells[i] := by
          rw [← hri]
          exact getElem_setRow_ne grid.cells row i _ hi' (Ne.symm hirow)
        subst this
        have hr' := hready _ (List.getElem_mem hi')
        refine ⟨?_, hr'.2.1, hr'.2.2, ?_⟩
        · simpa [repairAt_size] using hr'.1
        · have := hother i hirow hi'
          simpa [List.getD, hi'] using this
    · exact hstyles
    · exact h0

theorem write_repair_wf (tables : Tables) (grid : Grid) (row col width glyph style : Nat)
    (h : Grid.wf tables grid = true)
    (hrow : row < grid.size.rows)
    (hw : width = 1 ∨ width = 2)
    (hcol : col + width ≤ grid.size.cols)
    (hcell : cellOk tables { glyph, style, kind := if width = 2 then .lead else .narrow } = true)
    (hstyle : style < tables.styles.length)
    (hbreak :
      rowBreakOk tables
        (repairBreaks tables (writeGlyph (grid.cells.getD row []) col width glyph style)) = true) :
    Grid.wf tables (repairAt (writeAt grid row col width glyph style) tables row) = true := by
  have hready := writeAt_ready tables grid row col width glyph style h hrow hw hcol hcell hstyle
  have hp := wf_unpack tables grid h
  have hrowCells : row < grid.cells.length := by
    have : grid.cells.length = grid.size.rows := hp.2.2.2.2.1
    omega
  have hne : grid.cells.getD row [] ≠ [] := by
    have hlen := cells_getD_length_wf tables grid row h hrow
    intro hempty
    have hcols : grid.size.cols ≥ 1 := hp.2.1
    rw [hempty] at hlen
    simp at hlen
    omega
  have hwritten : (writeAt grid row col width glyph style).cells.getD row [] =
      writeGlyph (grid.cells.getD row []) col width glyph style := by
    have hget := hready.2.2.2.2.1
    cases hcells : grid.cells.getD row [] with
    | nil => exact (hne hcells).elim
    | cons head rest =>
      rw [hcells] at hget
      exact hget
  have hrowW : row < (writeAt grid row col width glyph style).cells.length := by
    simpa [hready.2.1, hp.2.2.2.2.1] using hrowCells
  have hneW : (writeAt grid row col width glyph style).cells.getD row [] ≠ [] := by
    rw [hwritten]
    intro hempty
    have hlenW : (writeGlyph (grid.cells.getD row []) col width glyph style).length = 0 := by
      rw [hempty]
      rfl
    have hlen := cells_getD_length_wf tables grid row h hrow
    have hcols : grid.size.cols ≥ 1 := hp.2.1
    rw [writeGlyph_length] at hlenW
    omega
  apply repairAt_wf tables (writeAt grid row col width glyph style) row
  · simpa [hready.1] using hp.1
  · simpa [hready.1] using hp.2.1
  · simpa [hready.1] using hp.2.2.1
  · simpa [hready.1] using hp.2.2.2.1
  · simpa [hready.1] using hready.2.1
  · intro r hr
    have := hready.2.2.1 r hr
    simpa [hready.1] using this
  · intro i hi hlt
    have hlt' : i < grid.cells.length := by
      simpa [hready.2.1, hp.2.2.2.2.1] using hlt
    exact hready.2.2.2.1 i hi hlt'
  · exact hrowW
  · exact hneW
  · rw [← hwritten] at hbreak
    exact hbreak
  · exact hready.2.2.2.2.2.1
  · exact hready.2.2.2.2.2.2.1

theorem putCluster_wf (grid : Grid) (tables : Tables) (row col limit : Nat) (cluster : String)
    (styleIx : Nat) (h : Grid.wf tables grid = true)
    (hrow : row < grid.size.rows) (hstyle : styleIx < tables.styles.length)
    (hlimit : limit ≤ grid.size.cols)
    (hsingle :
      (normalize cluster).toList.length = 1 ∨
        Hemoterm.Grapheme.singleCluster (normalize cluster).toList = true)
    (hbreak :
      col < limit →
        rowBreakOk (putCluster grid tables row col limit cluster styleIx).2.1
          ((putCluster grid tables row col limit cluster styleIx).1.cells.getD row []) = true) :
    Grid.wf (putCluster grid tables row col limit cluster styleIx).2.1
      (putCluster grid tables row col limit cluster styleIx).1 = true := by
  unfold putCluster
  split
  · exact h
  · dsimp
    split
    · rename_i hcol hwide
      have hcol' : col + 1 ≤ grid.size.cols := by
        have : ¬ col ≥ limit := hcol
        omega
      have hbr := hbreak (Nat.lt_of_not_ge hcol)
      simp [putCluster, hcol, hwide] at hbr
      have hp := wf_unpack tables grid h
      have hrowCells : row < grid.cells.length := by
        have : grid.cells.length = grid.size.rows := hp.2.2.2.2.1
        omega
      have hrowW : row < (writeAt grid row col 1 32 styleIx).cells.length := by
        have := writeAt_ready tables grid row col 1 32 styleIx h hrow (Or.inl rfl) hcol'
          (cellOk_space tables styleIx hstyle) hstyle
        simpa [this.2.1, hp.2.2.2.2.1] using hrowCells
      have hbr' :
          rowBreakOk tables
            (repairBreaks tables (writeGlyph (grid.cells.getD row []) col 1 32 styleIx)) = true := by
        have hrep := repairAt_getD (writeAt grid row col 1 32 styleIx) tables row hrowW
        change
            rowBreakOk tables
              ((repairAt (writeAt grid row col 1 32 styleIx) tables row).cells.getD row []) =
                true at hbr
        rw [hrep] at hbr
        have hne : grid.cells.getD row [] ≠ [] := by
          have hlen := cells_getD_length_wf tables grid row h hrow
          intro hempty
          have hcols : grid.size.cols ≥ 1 := hp.2.1
          rw [hempty] at hlen
          simp at hlen
          omega
        have hwritten := writeAt_getD grid row col 1 32 styleIx hrowCells
        cases hcells : grid.cells.getD row [] with
        | nil => exact (hne hcells).elim
        | cons head rest =>
          rw [hcells] at hwritten
          rw [hwritten] at hbr
          have hneW : writeGlyph (head :: rest) col 1 32 styleIx ≠ [] := by
            intro hempty
            have hlen0 : (writeGlyph (head :: rest) col 1 32 styleIx).length = 0 := by
              rw [hempty]
              rfl
            have hlenR : (head :: rest).length = grid.size.cols := by
              have hlen := cells_getD_length_wf tables grid row h hrow
              rw [hcells] at hlen
              exact hlen
            have hcols : grid.size.cols ≥ 1 := hp.2.1
            rw [writeGlyph_length] at hlen0
            omega
          cases hwri : writeGlyph (head :: rest) col 1 32 styleIx with
          | nil => exact (hneW hwri).elim
          | cons hcell restW =>
            simpa [hwri] using hbr
      exact write_repair_wf tables grid row col 1 32 styleIx h hrow (Or.inl rfl) hcol'
        (cellOk_space tables styleIx hstyle) hstyle hbr'
    · rename_i hcol hwide
      split
      · exact h
      · rename_i hover
        let text := normalize cluster
        let width := putWidth text
        have hw : width = 1 ∨ width = 2 := normalize_width cluster
        have hcolw : col + width ≤ grid.size.cols := Nat.le_of_not_gt hover
        have hwf' := internCluster_wf tables grid text h
        have hstyle' : styleIx < (internCluster tables text).1.styles.length := by
          simpa [internCluster_styles] using hstyle
        have hcell :
            cellOk (internCluster tables text).1
              { glyph := (internCluster tables text).2, style := styleIx,
                kind := if width = 2 then .lead else .narrow } = true := by
          apply internCluster_cellOk
          · exact normalize_safe cluster
          · exact hstyle
          · cases hw with
            | inl h1 => simp [h1]
            | inr h2 => simp [h2]
          · exact normalize_width_ne_zero cluster
          · exact hsingle
          · exact writesContinue_of_hsingle text hsingle
          · exact normalize_normalize cluster
          · simp [cellWidthOf]
            cases hw with
            | inl h1 => simp [width, h1]
            | inr h2 => simp [width, h2]
        have hbr := hbreak (Nat.lt_of_not_ge hcol)
        simp [putCluster, hcol, hwide, hover] at hbr
        have hp := wf_unpack (internCluster tables text).1 grid hwf'
        have hrowCells : row < grid.cells.length := by
          have : grid.cells.length = grid.size.rows := hp.2.2.2.2.1
          omega
        have hrowW :
            row < (writeAt grid row col width (internCluster tables text).2 styleIx).cells.length := by
          have := writeAt_ready (internCluster tables text).1 grid row col width
            (internCluster tables text).2 styleIx hwf' hrow hw hcolw hcell hstyle'
          simpa [this.2.1, hp.2.2.2.2.1] using hrowCells
        have hbr' :
            rowBreakOk (internCluster tables text).1
              (repairBreaks (internCluster tables text).1
                (writeGlyph (grid.cells.getD row []) col width (internCluster tables text).2 styleIx)) =
                true := by
          have hrep :=
            repairAt_getD (writeAt grid row col width (internCluster tables text).2 styleIx)
              (internCluster tables text).1 row hrowW
          change
              rowBreakOk (internCluster tables text).1
                ((repairAt (writeAt grid row col width (internCluster tables text).2 styleIx)
                    (internCluster tables text).1 row).cells.getD row []) =
                  true at hbr
          rw [hrep] at hbr
          have hne : grid.cells.getD row [] ≠ [] := by
            have hlen := cells_getD_length_wf (internCluster tables text).1 grid row hwf' hrow
            intro hempty
            have hcols : grid.size.cols ≥ 1 := hp.2.1
            rw [hempty] at hlen
            simp at hlen
            omega
          have hwritten :=
            writeAt_getD grid row col width (internCluster tables text).2 styleIx hrowCells
          cases hcells : grid.cells.getD row [] with
          | nil => exact (hne hcells).elim
          | cons head rest =>
            rw [hcells] at hwritten
            rw [hwritten] at hbr
            have hneW :
                writeGlyph (head :: rest) col width (internCluster tables text).2 styleIx ≠ [] := by
              intro hempty
              have hlen0 :
                  (writeGlyph (head :: rest) col width (internCluster tables text).2 styleIx).length =
                    0 := by
                rw [hempty]
                rfl
              have hlenR : (head :: rest).length = grid.size.cols := by
                have hlen := cells_getD_length_wf (internCluster tables text).1 grid row hwf' hrow
                rw [hcells] at hlen
                exact hlen
              have hcols : grid.size.cols ≥ 1 := hp.2.1
              rw [writeGlyph_length] at hlen0
              omega
            cases hwri :
                writeGlyph (head :: rest) col width (internCluster tables text).2 styleIx with
            | nil => exact (hneW hwri).elim
            | cons hcell restW =>
              simpa [hwri, width] using hbr
        simp
        exact write_repair_wf (internCluster tables text).1 grid row col width
          (internCluster tables text).2 styleIx hwf' hrow hw hcolw hcell hstyle' hbr'

theorem putCluster_styles (grid : Grid) (tables : Tables) (row col limit : Nat) (cluster : String)
    (styleIx : Nat) :
    (putCluster grid tables row col limit cluster styleIx).2.1.styles = tables.styles := by
  unfold putCluster
  split
  · rfl
  · dsimp
    split
    · rfl
    · split
      · rfl
      · cases h : internCluster tables (normalize cluster)
        simpa [h] using internCluster_styles tables (normalize cluster)

theorem putCluster_size (grid : Grid) (tables : Tables) (row col limit : Nat) (cluster : String)
    (styleIx : Nat) :
    (putCluster grid tables row col limit cluster styleIx).1.size = grid.size := by
  unfold putCluster
  split
  · rfl
  · dsimp
    split
    · exact (repairAt_size _ _ _).trans (writeAt_tables grid row col 1 32 styleIx)
    · split
      · rfl
      · cases h : internCluster tables (normalize cluster)
        exact (repairAt_size _ _ _).trans
          (writeAt_tables grid row col (putWidth (normalize cluster)) _ styleIx)

theorem putLoop_wf (grid : Grid) (tables : Tables) (row col limit : Nat) (clusters : List String)
    (styleIx : Nat) (h : Grid.wf tables grid = true)
    (hrow : row < grid.size.rows) (hstyle : styleIx < tables.styles.length)
    (hlimit : limit ≤ grid.size.cols)
    (hsingle : ∀ cluster ∈ clusters,
      (normalize cluster).toList.length = 1 ∨
        Hemoterm.Grapheme.singleCluster (normalize cluster).toList = true)
    (hbreak : ∀ grid tables col cluster styleIx,
      Grid.wf tables grid = true →
        row < grid.size.rows →
          styleIx < tables.styles.length →
            col < limit →
              rowBreakOk (putCluster grid tables row col limit cluster styleIx).2.1
                ((putCluster grid tables row col limit cluster styleIx).1.cells.getD row []) =
                  true) :
    Grid.wf (putLoop grid tables row col limit clusters styleIx).2.1
      (putLoop grid tables row col limit clusters styleIx).1 = true := by
  induction clusters generalizing grid tables col with
  | nil =>
    simp [putLoop]
    exact h
  | cons cluster rest ih =>
    unfold putLoop
    by_cases hcol : col ≥ limit
    · simp [hcol]
      exact h
    · simp [hcol]
      have h1 := putCluster_wf grid tables row col limit cluster styleIx h hrow hstyle hlimit
        (hsingle cluster (by simp))
        (fun hlt => hbreak grid tables col cluster styleIx h hrow hstyle hlt)
      have hstyle' :
          styleIx < (putCluster grid tables row col limit cluster styleIx).2.1.styles.length := by
        simpa [putCluster_styles] using hstyle
      have hrow' : row < (putCluster grid tables row col limit cluster styleIx).1.size.rows := by
        simpa [putCluster_size] using hrow
      have hlimit' : limit ≤ (putCluster grid tables row col limit cluster styleIx).1.size.cols := by
        simpa [putCluster_size] using hlimit
      exact ih _ _ _ h1 hrow' hstyle' hlimit'
        (fun c hc => hsingle c (List.mem_cons_of_mem _ hc))

theorem put_wf (grid : Grid) (tables : Tables) (row col limit : Nat) (clusters : List String)
    (style : Style) (h : Grid.wf tables grid = true)
    (hsingle : ∀ cluster ∈ clusters,
      (normalize cluster).toList.length = 1 ∨
        Hemoterm.Grapheme.singleCluster (normalize cluster).toList = true)
    (hbreak : ∀ grid' tables' col' cluster' styleIx',
      Grid.wf tables' grid' = true →
        row < grid'.size.rows →
          styleIx' < tables'.styles.length →
            col' < min limit grid.size.cols →
              rowBreakOk
                  (putCluster grid' tables' row col' (min limit grid.size.cols) cluster' styleIx').2.1
                ((putCluster grid' tables' row col' (min limit grid.size.cols) cluster' styleIx').1.cells.getD
                    row []) =
                  true) :
    Grid.wf (put grid tables row col limit clusters style).2.1
      (put grid tables row col limit clusters style).1 = true := by
  unfold put
  by_cases hrow : row ≥ grid.size.rows
  · simp [hrow]
    exact h
  · simp [hrow]
    have hwf := internStyle_wf tables grid style h
    have hstyle := internStyle_ix tables style
    have hp := wf_unpack tables grid h
    have hrow' : row < grid.size.rows := Nat.lt_of_not_ge hrow
    have hlimit : min limit grid.size.cols ≤ grid.size.cols := Nat.min_le_right _ _
    exact putLoop_wf grid (internStyle tables style).1 row col (min limit grid.size.cols)
      clusters (internStyle tables style).2 hwf hrow' hstyle hlimit hsingle hbreak

theorem fillLoop_wf (grid : Grid) (tables : Tables) (row col limit styleIx : Nat)
    (h : Grid.wf tables grid = true)
    (hrow : row < grid.size.rows) (hstyle : styleIx < tables.styles.length)
    (hlimit : limit ≤ grid.size.cols)
    (hbreak : ∀ grid col,
      Grid.wf tables grid = true →
        row < grid.size.rows →
          col < limit →
            rowBreakOk tables
              (repairBreaks tables (writeGlyph (grid.cells.getD row []) col 1 32 styleIx)) = true) :
    Grid.wf tables (fillLoop grid tables row col limit styleIx) = true := by
  induction hn : limit - col generalizing grid col with
  | zero =>
    have : col ≥ limit := by omega
    simp [fillLoop, this]
    exact h
  | succ n ih =>
    unfold fillLoop
    by_cases hcol : col ≥ limit
    · simp [hcol]
      exact h
    · simp [hcol]
      have hcolLt : col < limit := Nat.lt_of_not_ge hcol
      have hcol' : col + 1 ≤ grid.size.cols := by omega
      have hwf := write_repair_wf tables grid row col 1 32 styleIx h hrow (Or.inl rfl) hcol'
        (cellOk_space tables styleIx hstyle) hstyle (hbreak grid col h hrow hcolLt)
      have hrow' : row < (repairAt (writeAt grid row col 1 32 styleIx) tables row).size.rows := by
        simpa [repairAt_size, writeAt_tables] using hrow
      have hlimit' : limit ≤ (repairAt (writeAt grid row col 1 32 styleIx) tables row).size.cols := by
        simpa [repairAt_size, writeAt_tables] using hlimit
      have hdiff : limit - (col + 1) = n := by omega
      exact ih (repairAt (writeAt grid row col 1 32 styleIx) tables row) (col + 1) hwf hrow' hlimit'
        hdiff

theorem fill_wf (grid : Grid) (tables : Tables) (row col limit : Nat) (style : Style)
    (h : Grid.wf tables grid = true)
    (hbreak : ∀ grid' col',
      Grid.wf (internStyle tables style).1 grid' = true →
        row < grid'.size.rows →
          col' < min limit grid.size.cols →
            rowBreakOk (internStyle tables style).1
              (repairBreaks (internStyle tables style).1
                (writeGlyph (grid'.cells.getD row []) col' 1 32 (internStyle tables style).2)) =
                true) :
    Grid.wf (fill grid tables row col limit style).2 (fill grid tables row col limit style).1 = true := by
  unfold fill
  by_cases hrow : row ≥ grid.size.rows
  · simp [hrow]
    exact h
  · simp [hrow]
    have hwf := internStyle_wf tables grid style h
    have hstyle := internStyle_ix tables style
    have hrow' : row < grid.size.rows := Nat.lt_of_not_ge hrow
    have hlimit : min limit grid.size.cols ≤ grid.size.cols := Nat.min_le_right _ _
    exact fillLoop_wf grid (internStyle tables style).1 row col (min limit grid.size.cols)
      (internStyle tables style).2 hwf hrow' hstyle hlimit hbreak

#guard clusterWidthSafe "a" = 1
#guard clusterWidthSafe "中" = 2
#guard clusterWidthSafe "\t" = 1
#guard clusterWidthSafe (String.singleton (Char.ofNat 0x1B)) = 1
#guard clusterWidthSafe (String.singleton (Char.ofNat 0x7F)) = 1
#guard clusterWidthSafe (String.singleton (Char.ofNat 0x9B)) = 1
#guard clusterWidthSafe (String.singleton (Char.ofNat 0x202E)) = 1
#guard normalize "\t" = replacement
#guard normalize (String.singleton (Char.ofNat 0x0301)) = replacement

def demoStyle : Style :=
  { fg := .indexed 1, bg := .default, attrs := 0 }

def putText (grid : Grid) (col : Nat) (text : String) : Grid :=
  (put grid emptyTables 0 col grid.size.cols [text] demoStyle).1

def cellAt (grid : Grid) (row col : Nat) : Cell :=
  getCell (grid.cells.getD row []) col

def six : Grid :=
  blank { rows := 1, cols := 6 }

#guard Grid.wf emptyTables six
#guard
  let row :=
    { glyph := 97, style := 0, kind := .narrow } ::
      { glyph := 0x0903, style := 0, kind := .narrow } :: List.replicate 4 blankCell
  !Grid.wf emptyTables { size := { rows := 1, cols := 6 }, cells := [row] }
#guard
  let row :=
    { glyph := 0x0600, style := 0, kind := .narrow } ::
      { glyph := 97, style := 0, kind := .narrow } :: List.replicate 4 blankCell
  !Grid.wf emptyTables { size := { rows := 1, cols := 6 }, cells := [row] }
#guard
  let row := { glyph := 0x0600, style := 0, kind := .narrow } :: List.replicate 5 blankCell
  !Grid.wf emptyTables { size := { rows := 1, cols := 6 }, cells := [row] }
#guard
  let row := { glyph := 0x0903, style := 0, kind := .narrow } :: List.replicate 5 blankCell
  Grid.wf emptyTables { size := { rows := 1, cols := 6 }, cells := [row] }
#guard
  let tables := { emptyTables with clusters := ["ab"] }
  let row := { glyph := clusterBit, style := 0, kind := .narrow } :: List.replicate 5 blankCell
  !Grid.wf tables { size := { rows := 1, cols := 6 }, cells := [row] }
#guard
  let row := { glyph := 0x4E2D, style := 0, kind := .narrow } :: List.replicate 5 blankCell
  !Grid.wf emptyTables { size := { rows := 1, cols := 6 }, cells := [row] }
#guard
  let (g, tables, _) := put six emptyTables 0 0 6 ["e\u0301"] demoStyle
  Grid.wf tables g
#guard
  let (g, tables, _) :=
    put six emptyTables 0 0 6 [String.singleton (Char.ofNat 0x0600)] demoStyle
  Grid.wf tables g && cellAt g 0 0 = blankCell
#guard
  let (g, tables, _) := put six emptyTables 0 0 6 ["a"] demoStyle
  let (g, tables, _) :=
    put g tables 0 1 6 [String.singleton (Char.ofNat 0x0903)] demoStyle
  Grid.wf tables g && cellAt g 0 0 = { glyph := 97, style := 1, kind := .narrow } &&
    cellAt g 0 1 = blankCell

#guard
  let g := putText six 0 "中"
  cellAt g 0 0 = { glyph := 0x4E2D, style := 1, kind := .lead } &&
    cellAt g 0 1 = { glyph := 0, style := 1, kind := .tail }

#guard
  let g := putText (putText six 0 "中") 0 "a"
  cellAt g 0 0 = { glyph := 97, style := 1, kind := .narrow } &&
    cellAt g 0 1 = blankCell

#guard
  let g := putText (putText six 0 "中") 1 "a"
  cellAt g 0 0 = blankCell &&
    cellAt g 0 1 = { glyph := 97, style := 1, kind := .narrow }

#guard
  let g := putText (putText six 1 "中") 1 "a"
  cellAt g 0 1 = { glyph := 97, style := 1, kind := .narrow } &&
    cellAt g 0 2 = blankCell

#guard
  let g := putText (putText six 1 "中") 2 "a"
  cellAt g 0 1 = blankCell &&
    cellAt g 0 2 = { glyph := 97, style := 1, kind := .narrow }

#guard
  let g := putText (putText six 4 "中") 4 "a"
  cellAt g 0 4 = { glyph := 97, style := 1, kind := .narrow } &&
    cellAt g 0 5 = blankCell

#guard
  let g := putText (putText six 4 "中") 5 "a"
  cellAt g 0 4 = blankCell &&
    cellAt g 0 5 = { glyph := 97, style := 1, kind := .narrow }

#guard
  let g := putText six 0 (String.singleton (Char.ofNat 0x1B))
  cellAt g 0 0 = { glyph := 0xFFFD, style := 1, kind := .narrow }

#guard
  let g := putText six 0 (String.singleton (Char.ofNat 0x7F))
  cellAt g 0 0 = { glyph := 0xFFFD, style := 1, kind := .narrow }

#guard
  let g := putText six 0 (String.singleton (Char.ofNat 0x9B))
  cellAt g 0 0 = { glyph := 0xFFFD, style := 1, kind := .narrow }

#guard
  let g := putText six 0 (String.singleton (Char.ofNat 0x202E))
  cellAt g 0 0 = { glyph := 0xFFFD, style := 1, kind := .narrow }

#guard
  let (g, tables, col) := put six emptyTables 0 5 6 ["中"] demoStyle
  col = 6 && cellAt g 0 5 = { glyph := 32, style := 1, kind := .narrow } &&
    Grid.wf tables g

#guard
  let (g, tables, _) := put six emptyTables 0 0 6 ["中"] demoStyle
  let (g, tables) := fill g tables 0 0 6 demoStyle
  cellAt g 0 0 = { glyph := 32, style := 1, kind := .narrow } &&
    Grid.wf tables g

end Hemoterm.Grid
