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

def gridPaintOk (grid : Grid) : Bool :=
  grid.cells.all rowPaintOk

def tablesPrefix (base grown : Tables) : Prop :=
  (∃ extra, grown.styles = base.styles ++ extra) ∧
    (∃ extra, grown.clusters = base.clusters ++ extra)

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

theorem cellWidthOk_scalar (cell : Cell) (h : cellWidthOk cell = true) (ht : cell.kind ≠ .tail) :
    cell.glyph < clusterBit ∧ cell.glyph.isValidChar ∧
      clusterWidth (String.singleton (Char.ofNat cell.glyph)) ≠ 0 ∧
      putWidth (normalize (String.singleton (Char.ofNat cell.glyph))) = cellWidth cell := by
  unfold cellWidthOk at h
  simp [ht] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem cellOk_scalar_safe (tables : Tables) (cell : Cell)
    (h : cellOk tables cell = true) (ht : cell.kind ≠ .tail) (hg : cell.glyph < clusterBit) :
    unsafeScalar (Char.ofNat cell.glyph) = false := by
  unfold cellOk at h
  have hstyle : ¬ cell.style ≥ tables.styles.length := by
    intro hs
    simp [ht, hs] at h
  have hcluster : ¬ cell.glyph ≥ clusterBit := Nat.not_le_of_lt hg
  simp [ht, hstyle, hcluster] at h
  exact h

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
    (hwidth : putWidth (String.singleton c) = 2) :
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
  have hfitcol : ¬ t.grid.size.cols ≤ col + 1 := by omega
  unfold applyWrite
  simp [hrow, hcol, hbounds, hnorm, hwidth, hfitcol]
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

theorem applyWrite_step (adv : Adversary) (t : Term) (c : Char) :
    (applyWrite adv t c).step = t.step := by
  unfold applyWrite
  by_cases hb : t.rowOf ≥ t.grid.size.rows ∨ t.colOf adv ≥ t.grid.size.cols
  · simp [hb]
  · simp [hb]
    exact paintCell_step _ _ _ _ _ _ _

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
