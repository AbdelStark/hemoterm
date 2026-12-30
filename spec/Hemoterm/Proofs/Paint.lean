import Hemoterm.Proofs.Rows

namespace Hemoterm

open Hemoterm.Grid
open Hemoterm.Style
open Hemoterm.Width

def scalarGlyph (cell : Cell) : Bool :=
  cell.kind != .tail && cell.glyph < clusterBit

def stylesCanonical (tables : Tables) : Bool :=
  (List.range tables.styles.length).all fun ix =>
    match tables.styles[ix]? with
    | some style => (internStyle tables style).2 == ix
    | none => false

def stylesOk (tables : Tables) : Bool :=
  tables.styles.all styleOk

def cellWidthOk (cell : Cell) : Bool :=
  if cell.kind = .tail then true
  else
    let text := String.singleton (Char.ofNat cell.glyph)
    cell.glyph < clusterBit &&
      cell.glyph.isValidChar &&
      clusterWidth text ≠ 0 &&
      putWidth (normalize text) == cellWidth cell

def rowPaintOk (row : Row) : Bool :=
  row.all cellWidthOk

def cellChar (cell : Cell) : Char :=
  Char.ofNat cell.glyph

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

def gridPaintOk (tables : Tables) (grid : Grid) : Bool :=
  grid.cells.all rowPaintOk && gridBreakOk tables grid

def pendingReady (tables : Tables) (t : Term) (next : Grid) (row col : Nat) : Prop :=
  t.pending = [] ∨
    ∀ j, col ≤ j → j < next.size.cols →
      t.pos ≠ .known row j ∨
        (cellAt next row j).kind = .tail ∨
          Hemoterm.Grapheme.continuesCluster t.pending
            (cellLead tables (cellAt next row j)) = false

def tablesPrefix (base grown : Tables) : Prop :=
  (∃ extra, grown.styles = base.styles ++ extra) ∧
    (∃ extra, grown.clusters = base.clusters ++ extra)

theorem glyphChars_scalar (tables : Tables) (cell : Cell) (h : cell.glyph < clusterBit) :
    glyphChars tables cell.glyph = [Char.ofNat cell.glyph] := by
  have : ¬ cell.glyph ≥ clusterBit := Nat.not_le_of_lt h
  simp [glyphChars, this]

theorem cellLead_scalar (tables : Tables) (cell : Cell) (h : cell.glyph < clusterBit) :
    cellLead tables cell = cellChar cell := by
  simp [cellLead, cellChar, glyphChars_scalar tables cell h]

theorem cellLead_cons (tables : Tables) (cell : Cell) (c : Char) (rest : List Char)
    (h : glyphChars tables cell.glyph = c :: rest) :
    cellLead tables cell = c := by
  simp [cellLead, h]

theorem char_ofNat_glyph (cell : Cell) (h : cell.glyph.isValidChar) :
    (Char.ofNat cell.glyph).toNat = cell.glyph := by
  simp [Char.ofNat, h, Char.ofNatAux, Char.toNat]

theorem internStyle_hit (tables : Tables) (style : Style) (i : Nat)
    (h : tables.styles.findIdx? (· == style) = some i) :
    internStyle tables style = (tables, i) := by
  simp [internStyle, h]

theorem internStyle_canonical (tables : Tables) (ix : Nat)
    (hc : stylesCanonical tables = true) (hi : ix < tables.styles.length) :
    (internStyle tables (styleAt tables ix)).2 = ix := by
  have hmem : ix ∈ List.range tables.styles.length := List.mem_range.mpr hi
  have hall := (List.all_eq_true.mp hc) ix hmem
  have hget : tables.styles[ix]? = some (styleAt tables ix) := by
    simp [styleAt, List.getD, hi]
  simp [hget] at hall
  simpa [BEq.beq] using hall

theorem internStyle_canonical_tables (tables : Tables) (ix : Nat)
    (hc : stylesCanonical tables = true) (hi : ix < tables.styles.length) :
    (internStyle tables (styleAt tables ix)).1 = tables := by
  have hix := internStyle_canonical tables ix hc hi
  unfold internStyle at hix ⊢
  split
  · rfl
  · rename_i hnone
    simp [hnone] at hix
    omega

theorem styleAt_canonical (tables : Tables) (ix : Nat)
    (hc : stylesCanonical tables = true) (hi : ix < tables.styles.length) :
    styleAt tables (internStyle tables (styleAt tables ix)).2 = styleAt tables ix := by
  simp [internStyle_canonical tables ix hc hi]

theorem internStyle_prefix (base grown : Tables) (ix : Nat)
    (hp : tablesPrefix base grown)
    (hc : stylesCanonical base = true)
    (hi : ix < base.styles.length) :
    internStyle grown (styleAt base ix) = (grown, ix) := by
  have hfind : base.styles.findIdx? (· == styleAt base ix) = some ix := by
    have hix := internStyle_canonical base ix hc hi
    unfold internStyle at hix
    split at hix
    · rename_i i hsome
      simp at hix
      simpa [hix] using hsome
    · simp at hix
      omega
  obtain ⟨extra, hs⟩ := hp.1
  have hfindG : grown.styles.findIdx? (· == styleAt base ix) = some ix := by
    rw [hs, List.findIdx?_append, hfind]
    simp
  simp [internStyle, hfindG]

theorem styleAt_prefix (base grown : Tables) (ix : Nat)
    (hp : tablesPrefix base grown) (hi : ix < base.styles.length) :
    styleAt grown ix = styleAt base ix := by
  obtain ⟨extra, hs⟩ := hp.1
  have hiG : ix < grown.styles.length := by
    rw [hs]
    simp
    omega
  have hbase : styleAt base ix = base.styles[ix]'(hi) := by
    simp [styleAt, List.getD, hi]
  have hgrown : styleAt grown ix = grown.styles[ix]'(hiG) := by
    simp [styleAt, List.getD, hiG]
  rw [hbase, hgrown]
  simp [hs]
  exact List.getElem_append_left hi

theorem stylesOk_at (tables : Tables) (ix : Nat)
    (hs : stylesOk tables = true) (hi : ix < tables.styles.length) :
    styleOk (styleAt tables ix) = true := by
  have hmem : styleAt tables ix ∈ tables.styles := by
    simp [styleAt, List.getD, hi]
  exact (List.all_eq_true.mp hs) _ hmem

theorem normalize_scalar (c : Char) (hs : unsafeScalar c = false)
    (hw : clusterWidth (String.singleton c) ≠ 0) :
    normalize (String.singleton c) = String.singleton c := by
  rw [normalize_eq]
  have hany : (String.singleton c).toList.any unsafeScalar = false := by
    simp [String.toList_singleton, hs]
  have hbytes : ¬ (String.singleton c).utf8ByteSize > 32 := by
    have hle := c.utf8Size_le_four
    simp [String.utf8ByteSize_singleton]
    omega
  have hlen : ¬ (String.singleton c).toList.length > 8 := by
    simp [String.toList_singleton]
  have h32 : ¬ 32 < c.utf8Size := by
    have := c.utf8Size_le_four
    omega
  simp [hs, hw, h32]

theorem continuesCluster_nil (c : Char) :
    Hemoterm.Grapheme.continuesCluster [] c = false := by
  simp [Hemoterm.Grapheme.continuesCluster]

theorem internCluster_singleton (tables : Tables) (c : Char) :
    internCluster tables (String.singleton c) = (tables, c.toNat) := by
  simp [internCluster, String.toList_singleton]

theorem applyWrite_no_continue (adv : Adversary) (t : Term) (c : Char)
    (h : Hemoterm.Grapheme.continuesCluster t.pending c = false) :
    applyWrite adv t c =
      if t.rowOf ≥ t.grid.size.rows || t.colOf adv ≥ t.grid.size.cols then t
      else
        { paintText adv t t.rowOf (t.colOf adv) (String.singleton c) with
          pending := [c], clusterRow := t.rowOf, clusterCol := t.colOf adv } := by
  unfold applyWrite
  simp [h]

theorem rowOf_known (t : Term) (row col : Nat) (h : t.pos = .known row col) :
    t.rowOf = row := by
  simp [Term.rowOf, h]

theorem colOf_known (adv : Adversary) (t : Term) (row col : Nat) (h : t.pos = .known row col) :
    t.colOf adv = col := by
  simp [Term.colOf, h]

theorem damage_length (adv : Adversary) (tables : Tables) (row : Row) (step r c : Nat) :
    (damage adv tables row step r c).2.length = row.length := by
  unfold damage
  split
  · simp [setCell_length]
  · rfl

theorem writeRow_length (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style : Nat) :
    (writeRow adv tables row step r c width glyph style).2.length = row.length := by
  unfold writeRow
  by_cases hL : (decide (c > 0) && decide ((getCell row c).kind = .tail)) = true
  · by_cases hR :
        (decide (c + width < row.length) &&
          decide ((getCell row (c + width - 1)).kind = .lead)) = true
    · simp [hL, hR]
      split <;> simp [setCell_length, damage_length]
    · simp [hL, hR]
      split <;> simp [setCell_length, damage_length]
  · by_cases hR :
        (decide (c + width < row.length) &&
          decide ((getCell row (c + width - 1)).kind = .lead)) = true
    · simp [hL, hR]
      split <;> simp [setCell_length, damage_length]
    · simp [hL, hR]
      split <;> simp [setCell_length]

theorem getCell_damage_ne (adv : Adversary) (tables : Tables) (row : Row)
    (step r c i : Nat) (h : i ≠ c) :
    getCell (damage adv tables row step r c).2 i = getCell row i := by
  unfold damage
  split
  · exact getCell_setCell_ne row c i _ (Ne.symm h)
  · rfl

theorem getCell_writeRow_col (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style : Nat)
    (hc : c < row.length) (hw : width = 1 ∨ width = 2) (_hfit : c + width ≤ row.length) :
    getCell (writeRow adv tables row step r c width glyph style).2 c =
      { glyph, style, kind := if width = 2 then .lead else .narrow } := by
  unfold writeRow
  cases hw with
  | inl hw1 =>
    subst hw1
    by_cases hL : (decide (c > 0) && decide ((getCell row c).kind = .tail)) = true
    · by_cases hR :
          (decide (c + 1 < row.length) && decide ((getCell row c).kind = .lead)) = true
      · simp [hL, hR]
        rw [getCell_setCell_eq]
        simpa [damage_length] using hc
      · simp [hL, hR]
        rw [getCell_setCell_eq]
        simpa [damage_length] using hc
    · by_cases hR :
          (decide (c + 1 < row.length) && decide ((getCell row c).kind = .lead)) = true
      · simp [hL, hR]
        rw [getCell_setCell_eq]
        simpa [damage_length] using hc
      · simp [hL, hR]
        exact getCell_setCell_eq row c _ hc
  | inr hw2 =>
    subst hw2
    have hne : c ≠ c + 1 := by omega
    by_cases hL : (decide (c > 0) && decide ((getCell row c).kind = .tail)) = true
    · by_cases hR :
          (decide (c + 2 < row.length) && decide ((getCell row (c + 1)).kind = .lead)) = true
      · simp [hL, hR]
        rw [getCell_setCell_ne _ (c + 1) c _ hne.symm]
        rw [getCell_setCell_eq]
        simpa [damage_length] using hc
      · simp [hL, hR]
        rw [getCell_setCell_ne _ (c + 1) c _ hne.symm]
        rw [getCell_setCell_eq]
        simpa [damage_length] using hc
    · by_cases hR :
          (decide (c + 2 < row.length) && decide ((getCell row (c + 1)).kind = .lead)) = true
      · simp [hL, hR]
        rw [getCell_setCell_ne _ (c + 1) c _ hne.symm]
        rw [getCell_setCell_eq]
        simpa [damage_length] using hc
      · simp [hL, hR]
        rw [getCell_setCell_ne _ (c + 1) c _ hne.symm]
        exact getCell_setCell_eq row c _ hc

theorem getCell_writeRow_tail (adv : Adversary) (tables : Tables) (row : Row)
    (step r c glyph style : Nat)
    (hc : c + 1 < row.length) :
    getCell (writeRow adv tables row step r c 2 glyph style).2 (c + 1) =
      { glyph := 0, style, kind := .tail } := by
  unfold writeRow
  by_cases hL : (decide (c > 0) && decide ((getCell row c).kind = .tail)) = true
  · by_cases hR :
        (decide (c + 2 < row.length) && decide ((getCell row (c + 1)).kind = .lead)) = true
    · simp [hL, hR]
      rw [getCell_setCell_eq]
      simpa [damage_length, setCell_length] using hc
    · simp [hL, hR]
      rw [getCell_setCell_eq]
      simpa [damage_length, setCell_length] using hc
  · by_cases hR :
        (decide (c + 2 < row.length) && decide ((getCell row (c + 1)).kind = .lead)) = true
    · simp [hL, hR]
      rw [getCell_setCell_eq]
      simpa [damage_length, setCell_length] using hc
    · simp [hL, hR]
      rw [getCell_setCell_eq]
      simpa [setCell_length] using hc

theorem cells_getD_wf (tables : Tables) (grid : Grid) (row : Nat)
    (hwf : Grid.wf tables grid = true) (hr : row < grid.size.rows) :
    (grid.cells.getD row []).length = grid.size.cols := by
  have hp := wf_unpack tables grid hwf
  have hlen : grid.cells.length = grid.size.rows := hp.2.2.2.2.1
  have hmem : grid.cells[row]'(by omega) ∈ grid.cells := List.getElem_mem _
  have hrow := hp.2.2.2.2.2.1 _ hmem
  simp [List.getD, hlen, hr]
  exact hrow.1

theorem paintCell_row (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hfit : col + width ≤ (t.grid.cells.getD row []).length) :
    (paintCell t row col width glyph styleIx adv).grid.cells.getD row [] =
      (writeRow adv t.tables (t.grid.cells.getD row []) t.step row col width glyph styleIx).2 := by
  unfold paintCell
  cases hcells : t.grid.cells.getD row [] with
  | nil => cases hne hcells
  | cons head rest =>
    have hle : ¬ col + width > (head :: rest).length := by
      rw [hcells] at hfit
      omega
    have hrow : row < t.grid.cells.length := by
      cases Nat.lt_or_ge row t.grid.cells.length with
      | inl h => exact h
      | inr hge =>
        have hempty : t.grid.cells.getD row [] = [] := by
          simp [List.getD, List.getElem?_eq_none hge]
        rw [hempty] at hcells
        cases hcells
    have hle' : ¬ rest.length + 1 < col + width := by
      intro hlt
      apply hle
      omega
    simp [hle']
    exact getD_setRow_eq t.grid.cells row _ hrow

theorem applyWrite_known_cell (adv : Adversary) (t : Term) (row col : Nat) (c : Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hs : unsafeScalar c = false)
    (hw0 : clusterWidth (String.singleton c) ≠ 0)
    (hwide : ¬ (putWidth (String.singleton c) = 2 ∧ col + 1 ≥ t.grid.size.cols))
    (hcont : Hemoterm.Grapheme.continuesCluster t.pending c = false) :
    let width := putWidth (String.singleton c)
    let glyph := c.toNat
    let styleIx := (internStyle t.tables t.pen).2
    getCell ((applyWrite adv t c).grid.cells.getD row []) col =
      { glyph, style := styleIx, kind := if width = 2 then .lead else .narrow } := by
  have hnorm := normalize_scalar c hs hw0
  have hrow : t.rowOf = row := rowOf_known t row col hp
  have hcol : t.colOf adv = col := colOf_known adv t row col hp
  have hbounds : ¬ (row ≥ t.grid.size.rows ∨ col ≥ t.grid.size.cols) := by
    omega
  have hwidth : putWidth (String.singleton c) = 1 ∨ putWidth (String.singleton c) = 2 :=
    putWidth_one_or_two _
  have hcut : ¬ (putWidth (String.singleton c) = 2 ∧ col + 1 ≥ t.grid.size.cols) := hwide
  have hfit : col + putWidth (String.singleton c) ≤ (t.grid.cells.getD row []).length := by
    rw [hlen]
    cases hwidth with
    | inl h1 =>
      simp [h1]
      omega
    | inr h2 =>
      have hlt : col + 1 < t.grid.size.cols := by
        cases Nat.lt_or_ge (col + 1) t.grid.size.cols with
        | inl h => exact h
        | inr hge => exact (hwide ⟨h2, hge⟩).elim
      omega
  rw [applyWrite_no_continue adv t c hcont]
  simp [hrow, hcol, hbounds]
  unfold paintText
  simp [hnorm, hcut, internCluster_singleton]
  have hne' :
      ({ t with tables := (internStyle t.tables t.pen).1 } : Term).grid.cells.getD row [] ≠ [] := hne
  have hfit' :
      col + putWidth (String.singleton c) ≤
        (({ t with tables := (internStyle t.tables t.pen).1 } : Term).grid.cells.getD row []).length :=
    hfit
  change getCell
      ((paintCell { t with tables := (internStyle t.tables t.pen).1 } row col
          (putWidth (String.singleton c)) c.toNat (internStyle t.tables t.pen).2 adv).grid.cells.getD
        row [])
      col =
    { glyph := c.toNat, style := (internStyle t.tables t.pen).2,
      kind := if putWidth (String.singleton c) = 2 then .lead else .narrow }
  rw [paintCell_row _ row col (putWidth (String.singleton c)) c.toNat
    (internStyle t.tables t.pen).2 adv hne' hfit']
  have hc' : col < (t.grid.cells.getD row []).length := by
    rw [hlen]
    exact hc
  exact getCell_writeRow_col adv (internStyle t.tables t.pen).1 (t.grid.cells.getD row [])
    t.step row col (putWidth (String.singleton c)) c.toNat (internStyle t.tables t.pen).2
    hc' hwidth hfit

theorem paintCell_other_row (t : Term) (row col width glyph styleIx other : Nat) (adv : Adversary)
    (h : other ≠ row) :
    (paintCell t row col width glyph styleIx adv).grid.cells.getD other [] =
      t.grid.cells.getD other [] := by
  unfold paintCell
  cases hcells : t.grid.cells.getD row [] with
  | nil => rfl
  | cons head rest =>
    by_cases hfit : col + width > (head :: rest).length
    · have hlt : rest.length + 1 < col + width := by omega
      simp [hlt]
    · have hlt : ¬ rest.length + 1 < col + width := by omega
      simp [hlt]
      exact getD_setRow_ne t.grid.cells row other _ (Ne.symm h)

theorem paintCell_size (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary) :
    (paintCell t row col width glyph styleIx adv).grid.size = t.grid.size := by
  unfold paintCell
  cases t.grid.cells.getD row [] with
  | nil => rfl
  | cons head rest =>
    by_cases hfit : col + width > (head :: rest).length
    · have hlt : rest.length + 1 < col + width := by omega
      simp [hlt]
    · have hlt : ¬ rest.length + 1 < col + width := by omega
      simp [hlt]

theorem paintCell_pos (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary) :
    (paintCell t row col width glyph styleIx adv).pos = t.pos := by
  unfold paintCell
  cases t.grid.cells.getD row [] with
  | nil => rfl
  | cons head rest =>
    by_cases hfit : col + width > (head :: rest).length
    · have hlt : rest.length + 1 < col + width := by omega
      simp [hlt]
    · have hlt : ¬ rest.length + 1 < col + width := by omega
      simp [hlt]

theorem paintCell_pen (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary) :
    (paintCell t row col width glyph styleIx adv).pen = t.pen := by
  unfold paintCell
  split
  · rfl
  · split <;> rfl

theorem paintText_pen (adv : Adversary) (t : Term) (row col : Nat) (text : String) :
    (paintText adv t row col text).pen = t.pen := by
  unfold paintText
  exact paintCell_pen _ _ _ _ _ _ _

theorem applyWrite_pen (adv : Adversary) (t : Term) (c : Char) :
    (applyWrite adv t c).pen = t.pen := by
  unfold applyWrite
  by_cases hcont : Hemoterm.Grapheme.continuesCluster t.pending c = true
  · simp [hcont, paintText_pen]
  · have hfalse : Hemoterm.Grapheme.continuesCluster t.pending c = false := by
      cases h : Hemoterm.Grapheme.continuesCluster t.pending c <;> simp_all
    simp [hfalse]
    by_cases hb : t.rowOf ≥ t.grid.size.rows ∨ t.colOf adv ≥ t.grid.size.cols
    · simp [hb]
    · simp [hb, paintText_pen]

theorem paintText_other_row (adv : Adversary) (t : Term) (row col : Nat) (text : String)
    (other : Nat) (h : other ≠ row) :
    (paintText adv t row col text).grid.cells.getD other [] = t.grid.cells.getD other [] := by
  unfold paintText
  exact paintCell_other_row _ row col _ _ _ other adv h

theorem applyWrite_other_row (adv : Adversary) (t : Term) (c : Char) (other : Nat)
    (h : other ≠ t.rowOf)
    (hcont : Hemoterm.Grapheme.continuesCluster t.pending c = false) :
    (applyWrite adv t c).grid.cells.getD other [] = t.grid.cells.getD other [] := by
  rw [applyWrite_no_continue adv t c hcont]
  by_cases hb : t.rowOf ≥ t.grid.size.rows ∨ t.colOf adv ≥ t.grid.size.cols
  · simp [hb]
  · simp [hb]
    exact paintText_other_row adv t t.rowOf (t.colOf adv) (String.singleton c) other h

theorem applyWrite_known_pos (adv : Adversary) (t : Term) (row col : Nat) (c : Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hs : unsafeScalar c = false)
    (hw0 : clusterWidth (String.singleton c) ≠ 0)
    (hwide : ¬ (putWidth (String.singleton c) = 2 ∧ col + 1 ≥ t.grid.size.cols))
    (hcont : Hemoterm.Grapheme.continuesCluster t.pending c = false) :
    (applyWrite adv t c).pos =
      afterWrite t row col (putWidth (String.singleton c)) (stableScalar c) := by
  have hnorm := normalize_scalar c hs hw0
  have hrow : t.rowOf = row := rowOf_known t row col hp
  have hcol : t.colOf adv = col := colOf_known adv t row col hp
  have hbounds : ¬ (row ≥ t.grid.size.rows ∨ col ≥ t.grid.size.cols) := by
    omega
  have hcut : ¬ (putWidth (String.singleton c) = 2 ∧ col + 1 ≥ t.grid.size.cols) := hwide
  rw [applyWrite_no_continue adv t c hcont]
  simp [hrow, hcol, hbounds]
  unfold paintText
  simp [hnorm, internCluster_singleton, String.toList_singleton]
  have hcutIf : (putWidth (String.singleton c) = 2 ∧ t.grid.size.cols ≤ col + 1) = False := by
    apply eq_false
    intro h
    exact hcut ⟨h.1, h.2⟩
  simp [hcutIf]
  have hnocut :
      (!decide (putWidth (String.singleton c) = 2) ||
          !decide (t.grid.size.cols ≤ col + 1)) = true := by
    by_cases hw : putWidth (String.singleton c) = 2
    · have hlt : ¬ t.grid.size.cols ≤ col + 1 := by
        intro hle
        exact hcut ⟨hw, hle⟩
      simp [hw, hlt]
    · simp [hw]
  simp [hnocut]
  have hsize :
      (paintCell { t with tables := (internStyle t.tables t.pen).1 } row col
          (putWidth (String.singleton c)) c.toNat (internStyle t.tables t.pen).2 adv).grid.size =
        t.grid.size :=
    paintCell_size _ _ _ _ _ _ _
  have hpos :
      (paintCell { t with tables := (internStyle t.tables t.pen).1 } row col
          (putWidth (String.singleton c)) c.toNat (internStyle t.tables t.pen).2 adv).pos =
        t.pos :=
    paintCell_pos _ _ _ _ _ _ _
  unfold afterWrite
  rw [hsize, hpos, hp]

theorem cellWidthOk_scalar (cell : Cell) (h : cellWidthOk cell = true) (ht : cell.kind ≠ .tail) :
    cell.glyph < clusterBit ∧ cell.glyph.isValidChar ∧
      clusterWidth (String.singleton (Char.ofNat cell.glyph)) ≠ 0 ∧
      putWidth (normalize (String.singleton (Char.ofNat cell.glyph))) = cellWidth cell := by
  unfold cellWidthOk at h
  simp [ht] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem cellLead_of_widthOk (tables : Tables) (cell : Cell)
    (h : cellWidthOk cell = true) (ht : cell.kind ≠ .tail) :
    cellLead tables cell = Char.ofNat cell.glyph := by
  have hscalar := (cellWidthOk_scalar cell h ht).1
  simpa [cellChar] using cellLead_scalar tables cell hscalar

theorem cellOk_scalar_safe (tables : Tables) (cell : Cell)
    (h : cellOk tables cell = true) (ht : cell.kind ≠ .tail) (hg : cell.glyph < clusterBit) :
    unsafeScalar (Char.ofNat cell.glyph) = false := by
  unfold cellOk at h
  have hstyle : ¬ cell.style ≥ tables.styles.length := by
    intro hs
    simp [ht, hs] at h
  simp [ht, hstyle] at h
  cases hgText : glyphText tables cell.glyph with
  | none => simp [hgText] at h
  | some text =>
    have hcluster : ¬ cell.glyph ≥ clusterBit := Nat.not_le_of_lt hg
    have hvalid : cell.glyph.isValidChar := by
      simp [glyphText, hcluster] at hgText
      exact hgText.1
    have htext : text = String.singleton (Char.ofNat cell.glyph) := by
      simp [glyphText, hcluster, hvalid] at hgText
      exact hgText.symm
    simp [hgText, htext, Bool.and_eq_true] at h
    exact h.1.1.1.1.1

theorem cellAt_row (grid : Grid) (row col : Nat) :
    cellAt grid row col = getCell (grid.cells.getD row []) col :=
  rfl

theorem moveTo_ops (pen : Pen) (row col : Nat) :
    (moveTo pen row col).ops = pen.ops ++ motion pen.pos row col :=
  rfl

theorem setPen_ops (pen : Pen) (dst : Style) :
    (setPen pen dst).ops = pen.ops ++ styleTransition pen.style dst :=
  rfl

theorem rowPaint_ops (tables : Tables) (pen : Pen) (next : Grid) (row col : Nat) :
    (rowPaint tables pen next row col).ops =
      pen.ops ++ motion pen.pos row col ++
        styleTransition pen.style (styleAt tables (cellAt next row col).style) ++
        ((glyphChars tables (cellAt next row col).glyph).map Op.write) := by
  simp [rowPaint, moveTo, setPen, emitOps, List.append_assoc]

theorem cursorTrust_eq_afterWrite (tables : Tables) (t : Term) (row col : Nat) (cell : Cell)
    (hwidth : cellWidth cell = putWidth (String.singleton (Char.ofNat cell.glyph)))
    (hstable : stableCell tables cell = stableScalar (Char.ofNat cell.glyph))
    (hp : t.pos = .known row col) :
    cursorTrust tables t.grid.size.cols row col cell =
      afterWrite t row col (putWidth (String.singleton (Char.ofNat cell.glyph)))
        (stableScalar (Char.ofNat cell.glyph)) := by
  unfold cursorTrust afterWrite
  simp [hwidth, hstable, hp]

theorem applyWrite_known_tail (adv : Adversary) (t : Term) (row col : Nat) (c : Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col + 1 < t.grid.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hs : unsafeScalar c = false)
    (hw0 : clusterWidth (String.singleton c) ≠ 0)
    (hwidth : putWidth (String.singleton c) = 2)
    (hcont : Hemoterm.Grapheme.continuesCluster t.pending c = false) :
    getCell ((applyWrite adv t c).grid.cells.getD row []) (col + 1) =
      { glyph := 0, style := (internStyle t.tables t.pen).2, kind := .tail } := by
  have hnorm := normalize_scalar c hs hw0
  have hrow : t.rowOf = row := rowOf_known t row col hp
  have hcol : t.colOf adv = col := colOf_known adv t row col hp
  have hbounds : ¬ (row ≥ t.grid.size.rows ∨ col ≥ t.grid.size.cols) := by
    omega
  have hcut : ¬ (putWidth (String.singleton c) = 2 ∧ col + 1 ≥ t.grid.size.cols) := by
    intro h
    omega
  rw [applyWrite_no_continue adv t c hcont]
  simp [hrow, hcol, hbounds]
  unfold paintText
  simp [hnorm, internCluster_singleton, hwidth]
  have hcut' : ¬ t.grid.size.cols ≤ col + 1 := by omega
  simp [hcut']
  have hne' :
      ({ t with tables := (internStyle t.tables t.pen).1 } : Term).grid.cells.getD row [] ≠ [] := hne
  have hfit' :
      col + 2 ≤
        (({ t with tables := (internStyle t.tables t.pen).1 } : Term).grid.cells.getD row []).length := by
    change col + 2 ≤ (t.grid.cells.getD row []).length
    rw [hlen]
    omega
  change getCell
      ((paintCell { t with tables := (internStyle t.tables t.pen).1 } row col 2 c.toNat
          (internStyle t.tables t.pen).2 adv).grid.cells.getD row [])
      (col + 1) =
    { glyph := 0, style := (internStyle t.tables t.pen).2, kind := .tail }
  rw [paintCell_row _ row col 2 c.toNat (internStyle t.tables t.pen).2 adv hne' hfit']
  have hc' : col + 1 < (t.grid.cells.getD row []).length := by
    rw [hlen]
    exact hc
  exact getCell_writeRow_tail adv (internStyle t.tables t.pen).1 (t.grid.cells.getD row [])
    t.step row col c.toNat (internStyle t.tables t.pen).2 hc'

theorem stableCell_scalar (tables : Tables) (cell : Cell) (hg : cell.glyph < clusterBit) :
    stableCell tables cell = stableScalar (Char.ofNat cell.glyph) := by
  have : ¬ cell.glyph ≥ clusterBit := Nat.not_le_of_lt hg
  simp [stableCell, this, glyphChars_scalar tables cell hg]

theorem paintCell_step (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary) :
    (paintCell t row col width glyph styleIx adv).step = t.step := by
  unfold paintCell
  cases t.grid.cells.getD row [] with
  | nil => rfl
  | cons head rest =>
    by_cases hfit : col + width > (head :: rest).length
    · have hlt : rest.length + 1 < col + width := by omega
      simp [hlt]
    · have hlt : ¬ rest.length + 1 < col + width := by omega
      simp [hlt]

theorem paintText_step (adv : Adversary) (t : Term) (row col : Nat) (text : String) :
    (paintText adv t row col text).step = t.step := by
  unfold paintText
  exact paintCell_step _ _ _ _ _ _ _

theorem applyWrite_step (adv : Adversary) (t : Term) (c : Char) :
    (applyWrite adv t c).step = t.step := by
  unfold applyWrite
  by_cases hcont : Hemoterm.Grapheme.continuesCluster t.pending c = true
  · simp [hcont, paintText_step]
  · have hfalse : Hemoterm.Grapheme.continuesCluster t.pending c = false := by
      cases h : Hemoterm.Grapheme.continuesCluster t.pending c <;> simp_all
    simp [hfalse]
    by_cases hb : t.rowOf ≥ t.grid.size.rows ∨ t.colOf adv ≥ t.grid.size.cols
    · simp [hb]
    · simp [hb, paintText_step]

theorem run_write (adv : Adversary) (t : Term) (c : Char) :
    Term.run adv t [.write c] = { applyWrite adv t c with step := t.step + 1 } := by
  simp [Term.run, Term.stepOp, applyOp, applyWrite_step]

theorem run_motion_known (adv : Adversary) (t : Term) (row col : Nat)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols) :
    (Term.run adv t (motion t.pos row col)).pos = .known row col :=
  motion_sound adv t row col hr hc

def motionOp (op : Op) : Bool :=
  match op with
  | .cup _ _ => true
  | .cuf _ => true
  | .sgr _ => true
  | .sgrReset => true
  | _ => false

theorem stepOp_grid_motion (adv : Adversary) (t : Term) (op : Op) (h : motionOp op = true) :
    (t.stepOp adv op).grid = t.grid := by
  cases op with
  | cup r c => simp [Term.stepOp, applyOp]
  | cuf n =>
    simp [Term.stepOp, applyOp]
    cases t.pos <;> rfl
  | sgr ps => simp [Term.stepOp, applyOp]
  | sgrReset => simp [Term.stepOp, applyOp]
  | write c => simp [motionOp] at h
  | eraseLine => simp [motionOp] at h
  | clear => simp [motionOp] at h
  | hideCursor => simp [motionOp] at h
  | showCursor => simp [motionOp] at h
  | beginSync => simp [motionOp] at h
  | endSync => simp [motionOp] at h
  | setScrollRegion a b => simp [motionOp] at h
  | scrollUp n => simp [motionOp] at h
  | resetScrollRegion => simp [motionOp] at h

theorem run_grid_motion (adv : Adversary) (t : Term) (ops : List Op)
    (h : ops.all motionOp = true) :
    (Term.run adv t ops).grid = t.grid := by
  induction ops generalizing t with
  | nil => rfl
  | cons op rest ih =>
    have hop := (List.all_eq_true.mp h) op (by simp)
    have hrest : rest.all motionOp = true := by
      apply List.all_eq_true.mpr
      intro x hx
      exact (List.all_eq_true.mp h) x (List.mem_cons_of_mem _ hx)
    have hgrid : (t.stepOp adv op).grid = t.grid := stepOp_grid_motion adv t op hop
    simp [Term.run, ih _ hrest, hgrid]

theorem motion_ops (pos : Pos) (row col : Nat) : (motion pos row col).all motionOp = true := by
  cases pos with
  | arbitrary r => simp [motion, motionOp]
  | known r c =>
    simp [motion]
    split <;> simp [motionOp]

theorem styleTransition_ops (src dst : Style) : (styleTransition src dst).all motionOp = true := by
  simp [styleTransition]
  split <;> simp [motionOp]

theorem run_motion_grid (adv : Adversary) (t : Term) (row col : Nat) :
    (Term.run adv t (motion t.pos row col)).grid = t.grid :=
  run_grid_motion adv t _ (motion_ops t.pos row col)

theorem run_style_grid (adv : Adversary) (t : Term) (dst : Style) :
    (Term.run adv t (styleTransition t.pen dst)).grid = t.grid :=
  run_grid_motion adv t _ (styleTransition_ops t.pen dst)

theorem stepOp_pending_motion (adv : Adversary) (t : Term) (op : Op) (h : motionOp op = true) :
    (t.stepOp adv op).pending = [] := by
  cases op with
  | cup r c => simp [Term.stepOp, applyOp]
  | cuf n =>
    simp [Term.stepOp, applyOp]
    cases t.pos <;> rfl
  | sgr ps => simp [Term.stepOp, applyOp]
  | sgrReset => simp [Term.stepOp, applyOp]
  | write c => simp [motionOp] at h
  | eraseLine => simp [motionOp] at h
  | clear => simp [motionOp] at h
  | hideCursor => simp [motionOp] at h
  | showCursor => simp [motionOp] at h
  | beginSync => simp [motionOp] at h
  | endSync => simp [motionOp] at h
  | setScrollRegion a b => simp [motionOp] at h
  | scrollUp n => simp [motionOp] at h
  | resetScrollRegion => simp [motionOp] at h

theorem run_pending_motion (adv : Adversary) (t : Term) (ops : List Op)
    (h : ops.all motionOp = true) :
    ops = [] ∨ (Term.run adv t ops).pending = [] := by
  induction ops generalizing t with
  | nil => exact Or.inl rfl
  | cons op rest ih =>
    have hop := (List.all_eq_true.mp h) op (by simp)
    have hrest : rest.all motionOp = true := by
      apply List.all_eq_true.mpr
      intro x hx
      exact (List.all_eq_true.mp h) x (List.mem_cons_of_mem _ hx)
    cases ih (t.stepOp adv op) hrest with
    | inl hnil =>
      subst hnil
      exact Or.inr (stepOp_pending_motion adv t op hop)
    | inr hp =>
      exact Or.inr hp

theorem ready_pending_nil (adv : Adversary) (t : Term) (row col : Nat) (dst : Style)
    (hpend : t.pending = []) :
    (Term.run adv (Term.run adv t (motion t.pos row col))
        (styleTransition (Term.run adv t (motion t.pos row col)).pen dst)).pending = [] := by
  let moved := Term.run adv t (motion t.pos row col)
  have hmove : (motion t.pos row col) = [] ∨ moved.pending = [] :=
    run_pending_motion adv t _ (motion_ops t.pos row col)
  have hmoved : moved.pending = [] := by
    cases hmove with
    | inl hempty =>
      simp [moved, hempty, Term.run, hpend]
    | inr hp => exact hp
  have hstyle :
      styleTransition moved.pen dst = [] ∨
        (Term.run adv moved (styleTransition moved.pen dst)).pending = [] :=
    run_pending_motion adv moved _ (styleTransition_ops moved.pen dst)
  cases hstyle with
  | inl hempty =>
    change (Term.run adv moved (styleTransition moved.pen dst)).pending = []
    simp [hempty, Term.run, hmoved]
  | inr hp => exact hp

theorem motion_nil_known (pos : Pos) (row col : Nat) (h : motion pos row col = []) :
    pos = .known row col := by
  cases pos with
  | arbitrary r =>
    simp [motion] at h
  | known r c =>
    by_cases hr : r = row
    · by_cases hc : c = col
      · simp [hr, hc]
      · unfold motion at h
        simp [hr, hc] at h
        by_cases hlt : c < col
        · simp [hlt] at h
        · simp [hlt] at h
    · unfold motion at h
      simp [hr] at h

theorem pendingReady_nil (tables : Tables) (t : Term) (next : Grid) (row col : Nat)
    (h : t.pending = []) : pendingReady tables t next row col :=
  Or.inl h

theorem pendingReady_skip (tables : Tables) (t : Term) (next : Grid) (row col : Nat)
    (h : pendingReady tables t next row col) :
    pendingReady tables t next row (col + 1) := by
  cases h with
  | inl hempty => exact Or.inl hempty
  | inr hall =>
    refine Or.inr ?_
    intro j hj hjc
    exact hall j (Nat.le_of_succ_le hj) hjc

theorem applyWrite_pending_fresh (adv : Adversary) (t : Term) (c : Char)
    (hcont : Hemoterm.Grapheme.continuesCluster t.pending c = false)
    (hr : t.rowOf < t.grid.size.rows) (hc : t.colOf adv < t.grid.size.cols) :
    (applyWrite adv t c).pending = [c] := by
  rw [applyWrite_no_continue adv t c hcont]
  have hb : ¬ (t.rowOf ≥ t.grid.size.rows ∨ t.colOf adv ≥ t.grid.size.cols) := by
    omega
  simp [hb]

theorem pendingReady_hpend (tables : Tables) (t : Term) (next : Grid) (row col : Nat)
    (h : pendingReady tables t next row col)
    (hc : col < next.size.cols)
    (htail : (cellAt next row col).kind ≠ .tail) :
    motion t.pos row col ≠ [] ∨
      t.pending = [] ∨
        Hemoterm.Grapheme.continuesCluster t.pending
          (cellLead tables (cellAt next row col)) = false := by
  cases h with
  | inl hempty => exact Or.inr (Or.inl hempty)
  | inr hall =>
    have hj := hall col (Nat.le_refl _) hc
    cases hj with
    | inl hpos =>
      refine Or.inl ?_
      intro hm
      exact hpos (motion_nil_known t.pos row col hm)
    | inr h =>
      cases h with
      | inl ht => exact (htail ht).elim
      | inr hc' =>
        refine Or.inr (Or.inr ?_)
        exact hc'

theorem ready_no_continue (adv : Adversary) (t : Term) (row col : Nat) (dst : Style) (ch : Char)
    (hpend :
      motion t.pos row col ≠ [] ∨
        t.pending = [] ∨ Hemoterm.Grapheme.continuesCluster t.pending ch = false) :
    Hemoterm.Grapheme.continuesCluster
        (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition (Term.run adv t (motion t.pos row col)).pen dst)).pending
        ch =
      false := by
  let moved := Term.run adv t (motion t.pos row col)
  let ready := Term.run adv moved (styleTransition moved.pen dst)
  change Hemoterm.Grapheme.continuesCluster ready.pending ch = false
  by_cases hm : motion t.pos row col = []
  · have hmovedEq : moved = t := by
      simp [moved, hm, Term.run]
    by_cases hs : styleTransition t.pen dst = []
    · have hready : ready.pending = t.pending := by
        simp [ready, hmovedEq, hs, Term.run]
      rw [hready]
      cases hpend with
      | inl hmove => exact (hmove hm).elim
      | inr hpend =>
        cases hpend with
        | inl hempty =>
          simp [hempty, continuesCluster_nil]
        | inr hc => exact hc
    · have hready : ready.pending = [] := by
        have hrun := run_pending_motion adv moved _ (styleTransition_ops moved.pen dst)
        cases hrun with
        | inl hempty =>
          exact (hs (by simpa [hmovedEq] using hempty)).elim
        | inr hp => exact hp
      simp [hready, continuesCluster_nil]
  · have hmoved : moved.pending = [] := by
      have hrun := run_pending_motion adv t _ (motion_ops t.pos row col)
      cases hrun with
      | inl hempty => exact (hm hempty).elim
      | inr hp => exact hp
    by_cases hs : styleTransition moved.pen dst = []
    · have hready : ready.pending = moved.pending := by
        simp [ready, hs, Term.run]
      simp [hready, hmoved, continuesCluster_nil]
    · have hready : ready.pending = [] := by
        have hrun := run_pending_motion adv moved _ (styleTransition_ops moved.pen dst)
        cases hrun with
        | inl hempty => exact (hs hempty).elim
        | inr hp => exact hp
      simp [hready, continuesCluster_nil]

theorem stepOp_tables_motion (adv : Adversary) (t : Term) (op : Op) (h : motionOp op = true) :
    (t.stepOp adv op).tables = t.tables := by
  cases op with
  | cup r c => simp [Term.stepOp, applyOp]
  | cuf n =>
    simp [Term.stepOp, applyOp]
    cases t.pos <;> rfl
  | sgr ps => simp [Term.stepOp, applyOp]
  | sgrReset => simp [Term.stepOp, applyOp]
  | write c => simp [motionOp] at h
  | eraseLine => simp [motionOp] at h
  | clear => simp [motionOp] at h
  | hideCursor => simp [motionOp] at h
  | showCursor => simp [motionOp] at h
  | beginSync => simp [motionOp] at h
  | endSync => simp [motionOp] at h
  | setScrollRegion a b => simp [motionOp] at h
  | scrollUp n => simp [motionOp] at h
  | resetScrollRegion => simp [motionOp] at h

theorem run_tables_motion (adv : Adversary) (t : Term) (ops : List Op)
    (h : ops.all motionOp = true) :
    (Term.run adv t ops).tables = t.tables := by
  induction ops generalizing t with
  | nil => rfl
  | cons op rest ih =>
    have hop := (List.all_eq_true.mp h) op (by simp)
    have hrest : rest.all motionOp = true := by
      apply List.all_eq_true.mpr
      intro x hx
      exact (List.all_eq_true.mp h) x (List.mem_cons_of_mem _ hx)
    have ht : (t.stepOp adv op).tables = t.tables := stepOp_tables_motion adv t op hop
    simp [Term.run, ih _ hrest, ht]

theorem stepOp_pen_move (adv : Adversary) (t : Term) (op : Op)
    (h : (match op with | .cup _ _ => true | .cuf _ => true | _ => false) = true) :
    (t.stepOp adv op).pen = t.pen := by
  cases op <;> simp at h <;> simp [Term.stepOp, applyOp]
  cases t.pos <;> rfl

theorem run_pen_move (adv : Adversary) (t : Term) (ops : List Op)
    (h : ops.all (fun op => match op with | .cup _ _ => true | .cuf _ => true | _ => false) = true) :
    (Term.run adv t ops).pen = t.pen := by
  induction ops generalizing t with
  | nil => rfl
  | cons op rest ih =>
    have hop := (List.all_eq_true.mp h) op (by simp)
    have hrest :
        rest.all (fun op => match op with | .cup _ _ => true | .cuf _ => true | _ => false) = true := by
      apply List.all_eq_true.mpr
      intro x hx
      exact (List.all_eq_true.mp h) x (List.mem_cons_of_mem _ hx)
    have hp : (t.stepOp adv op).pen = t.pen := stepOp_pen_move adv t op hop
    simp [Term.run, ih _ hrest, hp]

theorem motion_move (pos : Pos) (row col : Nat) :
    (motion pos row col).all (fun op => match op with | .cup _ _ => true | .cuf _ => true | _ => false) =
      true := by
  cases pos with
  | arbitrary r => simp [motion]
  | known r c =>
    simp [motion]
    split <;> simp

theorem rowPaint_newOps (tables : Tables) (pen : Pen) (next : Grid) (row col : Nat) :
    ((rowPaint tables pen next row col).ops.drop pen.ops.length) =
      motion pen.pos row col ++
        styleTransition pen.style (styleAt tables (cellAt next row col).style) ++
        ((glyphChars tables (cellAt next row col).glyph).map Op.write) := by
  rw [rowPaint_ops]
  simp [List.append_assoc]

def styleOp (op : Op) : Bool :=
  match op with
  | .sgr _ => true
  | .sgrReset => true
  | _ => false

theorem styleTransition_styleOps (src dst : Style) :
    (styleTransition src dst).all styleOp = true := by
  simp [styleTransition]
  split <;> simp [styleOp]

theorem stepOp_pos_style (adv : Adversary) (t : Term) (op : Op) (h : styleOp op = true) :
    (t.stepOp adv op).pos = t.pos := by
  cases op with
  | sgr ps => simp [Term.stepOp, applyOp]
  | sgrReset => simp [Term.stepOp, applyOp]
  | write c => simp [styleOp] at h
  | cup r c => simp [styleOp] at h
  | cuf n => simp [styleOp] at h
  | eraseLine => simp [styleOp] at h
  | clear => simp [styleOp] at h
  | hideCursor => simp [styleOp] at h
  | showCursor => simp [styleOp] at h
  | beginSync => simp [styleOp] at h
  | endSync => simp [styleOp] at h
  | setScrollRegion a b => simp [styleOp] at h
  | scrollUp n => simp [styleOp] at h
  | resetScrollRegion => simp [styleOp] at h

theorem run_pos_style (adv : Adversary) (t : Term) (ops : List Op)
    (h : ops.all styleOp = true) :
    (Term.run adv t ops).pos = t.pos := by
  induction ops generalizing t with
  | nil => rfl
  | cons op rest ih =>
    have hop := (List.all_eq_true.mp h) op (by simp)
    have hrest : rest.all styleOp = true := by
      apply List.all_eq_true.mpr
      intro x hx
      exact (List.all_eq_true.mp h) x (List.mem_cons_of_mem _ hx)
    have hp : (t.stepOp adv op).pos = t.pos := stepOp_pos_style adv t op hop
    simp [Term.run, ih _ hrest, hp]

theorem cellAt_getElem (grid : Grid) (row col : Nat) (hr : row < grid.cells.length) :
    cellAt grid row col = getCell grid.cells[row] col := by
  simp [cellAt, List.getD, hr]

theorem cell_ok_at (tables : Tables) (grid : Grid) (row col : Nat)
    (hwf : Grid.wf tables grid = true)
    (hr : row < grid.size.rows) (hc : col < grid.size.cols) :
    cellOk tables (cellAt grid row col) = true := by
  have hp := wf_unpack tables grid hwf
  have hlen : grid.cells.length = grid.size.rows := hp.2.2.2.2.1
  have hrowlt : row < grid.cells.length := by omega
  have hmem : grid.cells[row] ∈ grid.cells := List.getElem_mem hrowlt
  have hrow := hp.2.2.2.2.2.1 _ hmem
  have hi : col < grid.cells[row].length := by
    rw [hrow.1]
    exact hc
  have hok := rowSafe_get tables grid.cells[row] col hrow.2.2 hi
  simpa [cellAt_getElem grid row col hrowlt] using hok

theorem cell_style_lt (tables : Tables) (grid : Grid) (row col : Nat)
    (hwf : Grid.wf tables grid = true)
    (hr : row < grid.size.rows) (hc : col < grid.size.cols)
    (htail : (cellAt grid row col).kind ≠ .tail) :
    (cellAt grid row col).style < tables.styles.length := by
  have hok := cell_ok_at tables grid row col hwf hr hc
  unfold cellOk at hok
  simp [htail] at hok
  exact hok.1

end Hemoterm
