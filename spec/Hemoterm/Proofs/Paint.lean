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
      putWidth (normalize text) == cellWidth cell

def rowPaintOk (row : Row) : Bool :=
  row.all cellWidthOk

def gridPaintOk (grid : Grid) : Bool :=
  grid.cells.all rowPaintOk

theorem glyphChars_scalar (tables : Tables) (cell : Cell) (h : cell.glyph < clusterBit) :
    glyphChars tables cell.glyph = [Char.ofNat cell.glyph] := by
  have : ¬ cell.glyph ≥ clusterBit := Nat.not_le_of_lt h
  simp [glyphChars, this]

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
    (hwide : ¬ (putWidth (String.singleton c) = 2 ∧ col + 1 ≥ t.grid.size.cols)) :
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
  unfold applyWrite
  simp [hrow, hcol, hbounds, hnorm, hcut]
  have hglyph : ¬ (putWidth (String.singleton c) = 1 ∧ putWidth (String.singleton c) = 2) := by
    intro h
    omega
  simp [hglyph]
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

theorem applyWrite_other_row (adv : Adversary) (t : Term) (c : Char) (other : Nat)
    (h : other ≠ t.rowOf) :
    (applyWrite adv t c).grid.cells.getD other [] = t.grid.cells.getD other [] := by
  unfold applyWrite
  by_cases hb : t.rowOf ≥ t.grid.size.rows ∨ t.colOf adv ≥ t.grid.size.cols
  · simp [hb]
  · simp [hb]
    apply paintCell_other_row
    exact h

theorem applyWrite_known_pos (adv : Adversary) (t : Term) (row col : Nat) (c : Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hs : unsafeScalar c = false)
    (hw0 : clusterWidth (String.singleton c) ≠ 0)
    (hwide : ¬ (putWidth (String.singleton c) = 2 ∧ col + 1 ≥ t.grid.size.cols)) :
    (applyWrite adv t c).pos =
      afterWrite t row col (putWidth (String.singleton c)) (stableScalar c) := by
  have hnorm := normalize_scalar c hs hw0
  have hrow : t.rowOf = row := rowOf_known t row col hp
  have hcol : t.colOf adv = col := colOf_known adv t row col hp
  have hbounds : ¬ (row ≥ t.grid.size.rows ∨ col ≥ t.grid.size.cols) := by
    omega
  have hcut : ¬ (putWidth (String.singleton c) = 2 ∧ col + 1 ≥ t.grid.size.cols) := hwide
  unfold applyWrite
  simp [hrow, hcol, hbounds, hnorm, hcut]
  have hglyph : ¬ (putWidth (String.singleton c) = 1 ∧ putWidth (String.singleton c) = 2) := by
    intro h
    omega
  simp [hglyph]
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

end Hemoterm
