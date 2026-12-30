import Hemoterm.Proofs.PaintCols

namespace Hemoterm

open Hemoterm.Grid
open Hemoterm.Style
open Hemoterm.Width

theorem styleOk_default : styleOk defaultStyle = true := by
  decide

theorem internStyle_default (base grown : Tables)
    (hp : tablesPrefix base grown)
    (hc : stylesCanonical base = true)
    (h0 : base.styles[0]? = some defaultStyle)
    (hlen : base.styles.length ≥ 1) :
    internStyle grown defaultStyle = (grown, 0) := by
  have hstyle : styleAt base 0 = defaultStyle := by
    simp [styleAt, List.getD, h0]
  have := internStyle_prefix base grown 0 hp hc (by omega)
  simpa [hstyle] using this

theorem blankFrom_walk_zero (next : Grid) (row : Nat) :
    blankFrom.walk next row 0 = 0 := by
  rw [blankFrom.walk.eq_def]
  simp

theorem blankFrom_walk_succ (next : Grid) (row c : Nat) :
    blankFrom.walk next row (c + 1) =
      if cellAt next row c == blankCell then blankFrom.walk next row c else c + 1 := by
  rw [blankFrom.walk.eq_def]
  simp

theorem blankFrom_walk_le (next : Grid) (row c : Nat) :
    blankFrom.walk next row c ≤ c := by
  induction c with
  | zero =>
    simp [blankFrom_walk_zero]
  | succ c ih =>
    rw [blankFrom_walk_succ]
    split
    · exact Nat.le_trans ih (Nat.le_succ _)
    · exact Nat.le_refl _

theorem blankFrom_walk_blank (next : Grid) (row c j : Nat)
    (h : blankFrom.walk next row c ≤ j) (hj : j < c) :
    cellAt next row j = blankCell := by
  induction c generalizing j with
  | zero =>
    exact (Nat.not_lt_zero j hj).elim
  | succ c ih =>
    rw [blankFrom_walk_succ] at h
    by_cases hb : (cellAt next row c == blankCell) = true
    · simp [hb] at h
      cases Nat.lt_succ_iff_lt_or_eq.mp hj with
      | inl hlt => exact ih j h hlt
      | inr heq =>
        subst heq
        exact beq_eq hb
    · have hb' : (cellAt next row c == blankCell) = false := by
        cases hbe : cellAt next row c == blankCell <;> simp_all
      simp [hb'] at h
      omega

theorem blankFrom_le (next : Grid) (row : Nat) :
    blankFrom next row ≤ next.size.cols :=
  blankFrom_walk_le next row next.size.cols

theorem blankFrom_blank (next : Grid) (row col : Nat)
    (h : blankFrom next row ≤ col) (hc : col < next.size.cols) :
    cellAt next row col = blankCell :=
  blankFrom_walk_blank next row next.size.cols col h hc

theorem rowErase_true (next : Grid) (row col last : Nat)
    (h : rowErase next row col last = true) :
    blankFrom next row ≤ col ∧ 4 ≤ last - col := by
  unfold rowErase at h
  simp [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem paintCell_tables_prefix (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary) :
    tablesPrefix t.tables (paintCell t row col width glyph styleIx adv).tables := by
  obtain ⟨extra, hs⟩ := paintCell_tables_grow t row col width glyph styleIx adv
  exact ⟨⟨extra, hs⟩, ⟨[], by rw [paintCell_clusters]; simp⟩⟩

theorem paintCell_space_cell (t : Term) (row col styleIx : Nat) (adv : Adversary)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hfit : col + 1 ≤ (t.grid.cells.getD row []).length) :
    getCell ((paintCell t row col 1 32 styleIx adv).grid.cells.getD row []) col =
      { glyph := 32, style := styleIx, kind := .narrow } := by
  rw [paintCell_row t row col 1 32 styleIx adv hne hfit]
  have hc : col < (t.grid.cells.getD row []).length := by omega
  exact getCell_writeRow_col adv t.tables (t.grid.cells.getD row []) t.step row col 1 32 styleIx
    hc (Or.inl rfl) hfit

theorem paintCell_space_keep (t : Term) (row col styleIx i : Nat) (adv : Adversary)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hfit : col + 1 ≤ (t.grid.cells.getD row []).length)
    (hi : i < (t.grid.cells.getD row []).length)
    (hic : i ≠ col)
    (hiL : ¬ (leftCut (t.grid.cells.getD row []) col = true ∧ i + 1 = col))
    (hiR : ¬ (rightCut (t.grid.cells.getD row []) col 1 = true ∧ i = col + 1)) :
    getCell ((paintCell t row col 1 32 styleIx adv).grid.cells.getD row []) i =
      getCell (t.grid.cells.getD row []) i := by
  rw [paintCell_row t row col 1 32 styleIx adv hne hfit]
  exact getCell_writeRow_keep adv t.tables (t.grid.cells.getD row []) t.step row col 1 32 styleIx i
    hi (Or.inl rfl) hfit hic (by omega) hiL hiR

theorem paintCell_space_ok (t : Term) (row col styleIx : Nat) (adv : Adversary)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hok : rowOk (t.grid.cells.getD row []) = true)
    (hfit : col + 1 ≤ (t.grid.cells.getD row []).length) :
    rowOk ((paintCell t row col 1 32 styleIx adv).grid.cells.getD row []) = true := by
  rw [paintCell_row t row col 1 32 styleIx adv hne hfit]
  exact writeRow_ok adv t.tables (t.grid.cells.getD row []) t.step row col 1 32 styleIx hok
    (Or.inl rfl) hfit

theorem range_drop_cons (cols k : Nat) (h : k < cols) :
    (List.range cols).drop k = k :: (List.range cols).drop (k + 1) := by
  have hlen : k < (List.range cols).length := by
    simpa using h
  rw [List.drop_eq_getElem_cons hlen]
  simp

theorem range_drop_ge (cols k : Nat) (h : cols ≤ k) :
    (List.range cols).drop k = [] :=
  List.drop_eq_nil_of_le (by simpa using h)

theorem eraseCols_nil (adv : Adversary) (row styleIx : Nat) (t : Term) :
    eraseCols adv row styleIx t [] = t :=
  rfl

theorem eraseCols_cons (adv : Adversary) (row styleIx : Nat) (t : Term) (c : Nat) (rest : List Nat) :
    eraseCols adv row styleIx t (c :: rest) =
      eraseCols adv row styleIx (paintCell t row c 1 32 styleIx adv) rest :=
  rfl

theorem eraseCols_pos (adv : Adversary) (row styleIx : Nat) (t : Term) (cols : List Nat) :
    (eraseCols adv row styleIx t cols).pos = t.pos := by
  induction cols generalizing t with
  | nil => rfl
  | cons c rest ih =>
    simp [eraseCols, ih, paintCell_pos]

theorem eraseCols_pen (adv : Adversary) (row styleIx : Nat) (t : Term) (cols : List Nat) :
    (eraseCols adv row styleIx t cols).pen = t.pen := by
  induction cols generalizing t with
  | nil => rfl
  | cons c rest ih =>
    simp [eraseCols, ih, paintCell_pen]

theorem eraseCols_size (adv : Adversary) (row styleIx : Nat) (t : Term) (cols : List Nat) :
    (eraseCols adv row styleIx t cols).grid.size = t.grid.size := by
  induction cols generalizing t with
  | nil => rfl
  | cons c rest ih =>
    simp [eraseCols, ih, paintCell_size]

theorem eraseCols_cells_length (adv : Adversary) (row styleIx : Nat) (t : Term) (cols : List Nat) :
    (eraseCols adv row styleIx t cols).grid.cells.length = t.grid.cells.length := by
  induction cols generalizing t with
  | nil => rfl
  | cons c rest ih =>
    simp [eraseCols, ih, paintCell_cells_length]

theorem eraseCols_other_row (adv : Adversary) (row styleIx other : Nat) (t : Term) (cols : List Nat)
    (h : other ≠ row) :
    (eraseCols adv row styleIx t cols).grid.cells.getD other [] = t.grid.cells.getD other [] := by
  induction cols generalizing t with
  | nil => rfl
  | cons c rest ih =>
    simpa [eraseCols] using
      (ih (paintCell t row c 1 32 styleIx adv)).trans
        (paintCell_other_row t row c 1 32 styleIx other adv h)

theorem eraseCols_prefix (adv : Adversary) (row styleIx : Nat) (t : Term) (cols : List Nat) :
    tablesPrefix t.tables (eraseCols adv row styleIx t cols).tables := by
  induction cols generalizing t with
  | nil => exact tablesPrefix_refl _
  | cons c rest ih =>
    simp [eraseCols]
    exact tablesPrefix_trans _ _ _
      (paintCell_tables_prefix t row c 1 32 styleIx adv) (ih _)

theorem eraseCols_row_length (adv : Adversary) (row styleIx : Nat) :
    ∀ rest t k cols,
      rest = (List.range cols).drop k →
      k ≤ cols →
      t.grid.size.cols = cols →
      row < t.grid.size.rows →
      (t.grid.cells.getD row []).length = cols →
      t.grid.cells.getD row [] ≠ [] →
      ((eraseCols adv row styleIx t rest).grid.cells.getD row []).length = cols := by
  intro rest
  induction rest with
  | nil =>
    intro t k cols _ _ _ _ hlen _
    exact hlen
  | cons c rest ih =>
    intro t k cols hrest hk hcols hr hlen hne
    have hklt : k < cols := by
      cases Nat.lt_or_ge k cols with
      | inl h => exact h
      | inr hge =>
        rw [range_drop_ge cols k hge] at hrest
        cases hrest
    have hc : c = k := by
      have := range_drop_cons cols k hklt
      rw [this] at hrest
      cases hrest
      rfl
    rw [hc]
    have hfit : k + 1 ≤ (t.grid.cells.getD row []).length := by
      rw [hlen]
      omega
    let t1 := paintCell t row k 1 32 styleIx adv
    have hlen1 : (t1.grid.cells.getD row []).length = cols := by
      rw [paintCell_row_length t row k 1 32 styleIx row adv, hlen]
    have hne1 : t1.grid.cells.getD row [] ≠ [] := by
      intro hempty
      have : (t1.grid.cells.getD row []).length = 0 := by
        rw [hempty]
        rfl
      rw [hlen1] at this
      omega
    have hsize1 : t1.grid.size.cols = cols := by
      rw [paintCell_size, hcols]
    have hr1 : row < t1.grid.size.rows := by
      rw [paintCell_size]
      exact hr
    have hrest1 : rest = (List.range cols).drop (k + 1) := by
      have := range_drop_cons cols k hklt
      rw [this] at hrest
      cases hrest
      rfl
    simp [eraseCols]
    exact ih t1 (k + 1) cols hrest1 (by omega) hsize1 hr1 hlen1 hne1

theorem eraseCols_ok (adv : Adversary) (row styleIx : Nat) :
    ∀ rest t k cols,
      rest = (List.range cols).drop k →
      k ≤ cols →
      t.grid.size.cols = cols →
      row < t.grid.size.rows →
      (t.grid.cells.getD row []).length = cols →
      t.grid.cells.getD row [] ≠ [] →
      rowOk (t.grid.cells.getD row []) = true →
      rowOk ((eraseCols adv row styleIx t rest).grid.cells.getD row []) = true := by
  intro rest
  induction rest with
  | nil =>
    intro t k cols _ _ _ _ _ _ hok
    exact hok
  | cons c rest ih =>
    intro t k cols hrest hk hcols hr hlen hne hok
    have hklt : k < cols := by
      cases Nat.lt_or_ge k cols with
      | inl h => exact h
      | inr hge =>
        rw [range_drop_ge cols k hge] at hrest
        cases hrest
    have hc : c = k := by
      have := range_drop_cons cols k hklt
      rw [this] at hrest
      cases hrest
      rfl
    rw [hc]
    have hfit : k + 1 ≤ (t.grid.cells.getD row []).length := by
      rw [hlen]
      omega
    let t1 := paintCell t row k 1 32 styleIx adv
    have hok1 : rowOk (t1.grid.cells.getD row []) = true :=
      paintCell_space_ok t row k styleIx adv hne hok hfit
    have hlen1 : (t1.grid.cells.getD row []).length = cols := by
      rw [paintCell_row_length t row k 1 32 styleIx row adv, hlen]
    have hne1 : t1.grid.cells.getD row [] ≠ [] := by
      intro hempty
      have : (t1.grid.cells.getD row []).length = 0 := by
        rw [hempty]
        rfl
      rw [hlen1] at this
      omega
    have hsize1 : t1.grid.size.cols = cols := by
      rw [paintCell_size, hcols]
    have hr1 : row < t1.grid.size.rows := by
      rw [paintCell_size]
      exact hr
    have hrest1 : rest = (List.range cols).drop (k + 1) := by
      have := range_drop_cons cols k hklt
      rw [this] at hrest
      cases hrest
      rfl
    simp [eraseCols]
    exact ih t1 (k + 1) cols hrest1 (by omega) hsize1 hr1 hlen1 hne1 hok1

theorem eraseCols_keep_before (adv : Adversary) (row styleIx : Nat) :
    ∀ rest t k cols i,
      rest = (List.range cols).drop k →
      k ≤ cols →
      t.grid.size.cols = cols →
      row < t.grid.size.rows →
      (t.grid.cells.getD row []).length = cols →
      t.grid.cells.getD row [] ≠ [] →
      rowOk (t.grid.cells.getD row []) = true →
      leftCut (t.grid.cells.getD row []) k = false ∨ k = cols →
      i < k →
      getCell ((eraseCols adv row styleIx t rest).grid.cells.getD row []) i =
        getCell (t.grid.cells.getD row []) i := by
  intro rest
  induction rest with
  | nil =>
    intro t k cols i _ _ _ _ _ _ _ _ _
    rfl
  | cons c rest ih =>
    intro t k cols i hrest hk hcols hr hlen hne hok hleft hi
    have hklt : k < cols := by
      cases Nat.lt_or_ge k cols with
      | inl h => exact h
      | inr hge =>
        rw [range_drop_ge cols k hge] at hrest
        cases hrest
    have hc : c = k := by
      have := range_drop_cons cols k hklt
      rw [this] at hrest
      cases hrest
      rfl
    rw [hc]
    have hleft' : leftCut (t.grid.cells.getD row []) k = false := by
      cases hleft with
      | inl h => exact h
      | inr h => omega
    have hfit : k + 1 ≤ (t.grid.cells.getD row []).length := by
      rw [hlen]
      omega
    have hiLen : i < (t.grid.cells.getD row []).length := by
      rw [hlen]
      omega
    have hic : i ≠ k := Nat.ne_of_lt hi
    have hiL : ¬ (leftCut (t.grid.cells.getD row []) k = true ∧ i + 1 = k) := by
      intro hcut
      rw [hleft'] at hcut
      cases hcut.1
    have hiR : ¬ (rightCut (t.grid.cells.getD row []) k 1 = true ∧ i = k + 1) := by
      intro hcut
      omega
    let t1 := paintCell t row k 1 32 styleIx adv
    have hkeep : getCell (t1.grid.cells.getD row []) i = getCell (t.grid.cells.getD row []) i :=
      paintCell_space_keep t row k styleIx i adv hne hfit hiLen hic hiL hiR
    have hok1 : rowOk (t1.grid.cells.getD row []) = true :=
      paintCell_space_ok t row k styleIx adv hne hok hfit
    have hlen1 : (t1.grid.cells.getD row []).length = cols := by
      rw [paintCell_row_length t row k 1 32 styleIx row adv, hlen]
    have hne1 : t1.grid.cells.getD row [] ≠ [] := by
      intro hempty
      have : (t1.grid.cells.getD row []).length = 0 := by
        rw [hempty]
        rfl
      rw [hlen1] at this
      omega
    have hsize1 : t1.grid.size.cols = cols := by
      rw [paintCell_size, hcols]
    have hr1 : row < t1.grid.size.rows := by
      rw [paintCell_size]
      exact hr
    have hrest1 : rest = (List.range cols).drop (k + 1) := by
      have := range_drop_cons cols k hklt
      rw [this] at hrest
      cases hrest
      rfl
    have hcellk : getCell (t1.grid.cells.getD row []) k =
        { glyph := 32, style := styleIx, kind := .narrow } :=
      paintCell_space_cell t row k styleIx adv hne hfit
    have hleft1 : leftCut (t1.grid.cells.getD row []) (k + 1) = false ∨ k + 1 = cols := by
      by_cases hlast : k + 1 = cols
      · exact Or.inr hlast
      · refine Or.inl ?_
        have hk1 : k + 1 < cols := by omega
        have hnotTail : (getCell (t1.grid.cells.getD row []) (k + 1)).kind ≠ .tail := by
          have hn := rowOk_narrow (t1.grid.cells.getD row []) k hok1
            (by rw [hlen1]; omega) (by rw [hcellk])
          cases hn.2 with
          | inl hlenEq =>
            rw [hlen1] at hlenEq
            omega
          | inr hnt => exact hnt
        exact leftCut_of_not_tail _ _ hnotTail
    have hih :=
      ih t1 (k + 1) cols i hrest1 (by omega) hsize1 hr1 hlen1 hne1 hok1 hleft1 (by omega)
    simpa [eraseCols, t1] using hih.trans hkeep

theorem eraseCols_blank (adv : Adversary) (row styleIx : Nat) :
    ∀ rest t k cols j,
      rest = (List.range cols).drop k →
      k ≤ cols →
      t.grid.size.cols = cols →
      row < t.grid.size.rows →
      (t.grid.cells.getD row []).length = cols →
      t.grid.cells.getD row [] ≠ [] →
      rowOk (t.grid.cells.getD row []) = true →
      leftCut (t.grid.cells.getD row []) k = false ∨ k = cols →
      k ≤ j →
      j < cols →
      getCell ((eraseCols adv row styleIx t rest).grid.cells.getD row []) j =
        { glyph := 32, style := styleIx, kind := .narrow } := by
  intro rest
  induction rest with
  | nil =>
    intro t k cols j hrest hk _ _ _ _ _ _ hkj hj
    have hdrop : (List.range cols).drop k = [] := hrest.symm
    have : cols ≤ k := by
      have := List.drop_eq_nil_iff.mp hdrop
      simpa using this
    omega
  | cons c rest ih =>
    intro t k cols j hrest hk hcols hr hlen hne hok hleft hkj hj
    have hklt : k < cols := by omega
    have hc : c = k := by
      have := range_drop_cons cols k hklt
      rw [this] at hrest
      cases hrest
      rfl
    rw [hc]
    have hleft' : leftCut (t.grid.cells.getD row []) k = false := by
      cases hleft with
      | inl h => exact h
      | inr h => omega
    have hfit : k + 1 ≤ (t.grid.cells.getD row []).length := by
      rw [hlen]
      omega
    let t1 := paintCell t row k 1 32 styleIx adv
    have hok1 : rowOk (t1.grid.cells.getD row []) = true :=
      paintCell_space_ok t row k styleIx adv hne hok hfit
    have hlen1 : (t1.grid.cells.getD row []).length = cols := by
      rw [paintCell_row_length t row k 1 32 styleIx row adv, hlen]
    have hne1 : t1.grid.cells.getD row [] ≠ [] := by
      intro hempty
      have : (t1.grid.cells.getD row []).length = 0 := by
        rw [hempty]
        rfl
      rw [hlen1] at this
      omega
    have hsize1 : t1.grid.size.cols = cols := by
      rw [paintCell_size, hcols]
    have hr1 : row < t1.grid.size.rows := by
      rw [paintCell_size]
      exact hr
    have hrest1 : rest = (List.range cols).drop (k + 1) := by
      have := range_drop_cons cols k hklt
      rw [this] at hrest
      cases hrest
      rfl
    have hcellk : getCell (t1.grid.cells.getD row []) k =
        { glyph := 32, style := styleIx, kind := .narrow } :=
      paintCell_space_cell t row k styleIx adv hne hfit
    have hleft1 : leftCut (t1.grid.cells.getD row []) (k + 1) = false ∨ k + 1 = cols := by
      by_cases hlast : k + 1 = cols
      · exact Or.inr hlast
      · refine Or.inl ?_
        have hnotTail : (getCell (t1.grid.cells.getD row []) (k + 1)).kind ≠ .tail := by
          have hn := rowOk_narrow (t1.grid.cells.getD row []) k hok1
            (by rw [hlen1]; omega) (by rw [hcellk])
          cases hn.2 with
          | inl hlenEq =>
            rw [hlen1] at hlenEq
            omega
          | inr hnt => exact hnt
        exact leftCut_of_not_tail _ _ hnotTail
    by_cases hjk : j = k
    · rw [hjk]
      have hkeep :=
        eraseCols_keep_before adv row styleIx rest t1 (k + 1) cols k hrest1 (by omega) hsize1 hr1
          hlen1 hne1 hok1 hleft1 (Nat.lt_succ_self k)
      simpa [eraseCols, t1] using hkeep.trans hcellk
    · have hj1 : k + 1 ≤ j := by omega
      simpa [eraseCols, t1] using
        ih t1 (k + 1) cols j hrest1 (by omega) hsize1 hr1 hlen1 hne1 hok1 hleft1 hj1 hj

theorem eraseFrom_row (adv : Adversary) (t : Term) (row col : Nat)
    (hr : row < t.grid.size.rows) :
    eraseFrom adv t row col =
      eraseCols adv row (internStyle t.tables t.pen).2
        { t with tables := (internStyle t.tables t.pen).1 }
        ((List.range t.grid.size.cols).drop col) := by
  unfold eraseFrom
  have : ¬ row ≥ t.grid.size.rows := Nat.not_le_of_lt hr
  simp [this]

theorem run_eraseLine (adv : Adversary) (t : Term) :
    Term.run adv t [.eraseLine] =
      { clearPending (eraseFrom adv t t.rowOf (t.colOf adv)) with
        step := (eraseFrom adv t t.rowOf (t.colOf adv)).step + 1 } := by
  simp [Term.run, Term.stepOp, applyOp, clearPending]

theorem cells_length_of_wf (tables : Tables) (grid : Grid)
    (h : Grid.wf tables grid = true) :
    grid.cells.length = grid.size.rows :=
  (wf_unpack tables grid h).2.2.2.2.1

theorem eraseFrom_sound (adv : Adversary) (tables : Tables) (next : Grid) (t : Term)
    (row col : Nat)
    (hn : Grid.wf tables next = true)
    (hcanon : stylesCanonical tables = true)
    (hpref : tablesPrefix tables t.tables)
    (hpen : t.pen = defaultStyle)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows)
    (hc : col < next.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = next.size.cols)
    (hok : rowOk (t.grid.cells.getD row []) = true)
    (hleft : leftCut (t.grid.cells.getD row []) col = false) :
    let t' := eraseFrom adv t row col
    t'.grid.size = next.size ∧
      t'.pen = defaultStyle ∧
      t'.pos = t.pos ∧
      t'.grid.cells.length = t.grid.cells.length ∧
      tablesPrefix tables t'.tables ∧
      (∀ other, other ≠ row → t'.grid.cells.getD other [] = t.grid.cells.getD other []) ∧
      (t'.grid.cells.getD row []).length = next.size.cols ∧
      rowOk (t'.grid.cells.getD row []) = true ∧
      (∀ i, i < col →
        getCell (t'.grid.cells.getD row []) i = getCell (t.grid.cells.getD row []) i) ∧
      (∀ j, col ≤ j → j < next.size.cols →
        getCell (t'.grid.cells.getD row []) j = blankCell) := by
  have hp := wf_unpack tables next hn
  have hstyles0 : tables.styles[0]? = some defaultStyle := hp.2.2.2.2.2.2.2
  have hstylesLen : tables.styles.length ≥ 1 := hp.2.2.2.2.2.2.1
  have hinter : internStyle t.tables defaultStyle = (t.tables, 0) :=
    internStyle_default tables t.tables hpref hcanon hstyles0 hstylesLen
  have hrT : row < t.grid.size.rows := by
    rw [hsize]
    exact hr
  have hcols : t.grid.size.cols = next.size.cols := by
    rw [hsize]
  have hleft' : leftCut (t.grid.cells.getD row []) col = false ∨ col = next.size.cols :=
    Or.inl hleft
  have hupd :
      ({ t with tables := t.tables, pen := defaultStyle } : Term) = t := by
    cases t
    exact congrArg (fun pen => Term.mk _ _ pen _ _ _ _ _ _ _) hpen.symm
  rw [eraseFrom_row adv t row col hrT, hpen, hinter, hupd]
  have hlenE :=
    eraseCols_row_length adv row 0 ((List.range t.grid.size.cols).drop col) t col t.grid.size.cols
      (by rw [hcols]) (by rw [hcols]; exact Nat.le_of_lt hc) rfl hrT
      (by rw [hlen, hcols]) hne
  have hokE :=
    eraseCols_ok adv row 0 ((List.range t.grid.size.cols).drop col) t col t.grid.size.cols
      (by rw [hcols]) (by rw [hcols]; exact Nat.le_of_lt hc) rfl hrT
      (by rw [hlen, hcols]) hne hok
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hokE, ?_, ?_⟩
  · simp [eraseCols_size, hsize]
  · simp [eraseCols_pen, hpen]
  · exact eraseCols_pos adv row 0 t _
  · exact eraseCols_cells_length adv row 0 t _
  · exact tablesPrefix_trans tables t.tables _ hpref (eraseCols_prefix adv row 0 t _)
  · intro other hother
    exact eraseCols_other_row adv row 0 other t _ hother
  · rw [hlenE, hcols]
  · intro i hi
    exact eraseCols_keep_before adv row 0 ((List.range t.grid.size.cols).drop col) t col
      t.grid.size.cols i (by rw [hcols]) (by rw [hcols]; exact Nat.le_of_lt hc) rfl hrT
      (by rw [hlen, hcols]) hne hok (by
        cases hleft' with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (by rw [hcols, h])) hi
  · intro j hj hjc
    have :=
      eraseCols_blank adv row 0 ((List.range t.grid.size.cols).drop col) t col t.grid.size.cols j
        (by rw [hcols]) (by rw [hcols]; exact Nat.le_of_lt hc) rfl hrT
        (by rw [hlen, hcols]) hne hok (by
          cases hleft' with
          | inl h => exact Or.inl h
          | inr h => exact Or.inr (by rw [hcols, h])) hj (by rw [hcols]; exact hjc)
    simpa [blankCell] using this

theorem erase_ready (adv : Adversary) (t : Term) (row col : Nat)
    (hpenOk : styleOk t.pen = true)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols) :
    let moved := Term.run adv t (motion t.pos row col)
    let ready := Term.run adv moved (styleTransition moved.pen defaultStyle)
    ready.pos = .known row col ∧ ready.grid = t.grid ∧ ready.tables = t.tables ∧
      ready.pen = defaultStyle := by
  let moved := Term.run adv t (motion t.pos row col)
  let ready := Term.run adv moved (styleTransition moved.pen defaultStyle)
  have hmove := rowPaint_after_move adv t row col hr hc
  have hstyle := rowPaint_after_style adv moved defaultStyle
    (by rw [hmove.2.2.2]; exact hpenOk) styleOk_default
  refine ⟨?_, ?_, ?_, hstyle.1⟩
  · rw [hstyle.2.2.2, hmove.1]
  · rw [hstyle.2.1, hmove.2.1]
  · rw [hstyle.2.2.1, hmove.2.2.1]

theorem paintCols_erase_ops (tables : Tables) (prev next : Grid) (row last : Nat)
    (pen : Pen) (col : Nat)
    (hcol : ¬ col ≥ last) (hskip : rowSkip prev next row col = false)
    (herase : rowErase next row col last = true) :
    ((paintCols tables prev next row last pen col).ops.drop pen.ops.length) =
      motion pen.pos row col ++ styleTransition pen.style defaultStyle ++ [.eraseLine] := by
  rw [paintCols_erase tables prev next row last pen col hcol hskip herase]
  simp [emitOps, setPen, moveTo, List.append_assoc]

theorem paintCols_erase_style (tables : Tables) (prev next : Grid) (row last : Nat)
    (pen : Pen) (col : Nat)
    (hcol : ¬ col ≥ last) (hskip : rowSkip prev next row col = false)
    (herase : rowErase next row col last = true) :
    (paintCols tables prev next row last pen col).style = defaultStyle := by
  rw [paintCols_erase tables prev next row last pen col hcol hskip herase]
  simp [emitOps, setPen]

theorem paintCols_erase_pos (tables : Tables) (prev next : Grid) (row last : Nat)
    (pen : Pen) (col : Nat)
    (hcol : ¬ col ≥ last) (hskip : rowSkip prev next row col = false)
    (herase : rowErase next row col last = true) :
    (paintCols tables prev next row last pen col).pos = .known row col := by
  rw [paintCols_erase tables prev next row last pen col hcol hskip herase]
  simp [emitOps, setPen, moveTo]

theorem eraseLine_sound (adv : Adversary) (tables : Tables) (next : Grid) (t : Term)
    (row col : Nat)
    (hn : Grid.wf tables next = true)
    (hcanon : stylesCanonical tables = true)
    (hpref : tablesPrefix tables t.tables)
    (hpen : t.pen = defaultStyle)
    (hpos : t.pos = .known row col)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows)
    (hc : col < next.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = next.size.cols)
    (hok : rowOk (t.grid.cells.getD row []) = true)
    (hleft : leftCut (t.grid.cells.getD row []) col = false) :
    let t' := Term.run adv t [.eraseLine]
    t'.grid.size = next.size ∧
      t'.pen = defaultStyle ∧
      t'.pos = t.pos ∧
      t'.grid.cells.length = t.grid.cells.length ∧
      tablesPrefix tables t'.tables ∧
      (∀ other, other ≠ row → t'.grid.cells.getD other [] = t.grid.cells.getD other []) ∧
      (t'.grid.cells.getD row []).length = next.size.cols ∧
      rowOk (t'.grid.cells.getD row []) = true ∧
      (∀ i, i < col →
        getCell (t'.grid.cells.getD row []) i = getCell (t.grid.cells.getD row []) i) ∧
      (∀ j, col ≤ j → j < next.size.cols →
        getCell (t'.grid.cells.getD row []) j = blankCell) := by
  have hrowOf : t.rowOf = row := rowOf_known t row col hpos
  have hcolOf : t.colOf adv = col := colOf_known adv t row col hpos
  have herase := eraseFrom_sound adv tables next t row col hn hcanon hpref hpen hsize hr hc
    hne hlen hok hleft
  rw [run_eraseLine, hrowOf, hcolOf]
  simpa [clearPending] using herase

theorem erase_row_eq (adv : Adversary) (tables : Tables) (prev next : Grid)
    (t : Term) (pen : Pen) (row col last : Nat)
    (_hp : Grid.wf tables prev = true)
    (hn : Grid.wf tables next = true)
    (hcanon : stylesCanonical tables = true)
    (_hstyles : stylesOk tables = true)
    (_hsize : prev.size = next.size)
    (hr : row < next.size.rows)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hpenOk : styleOk t.pen = true)
    (hpref : tablesPrefix tables t.tables)
    (htsize : t.grid.size = next.size)
    (hinv : RowInv (prev.cells.getD row []) (next.cells.getD row [])
      (t.grid.cells.getD row []) col next.size.cols)
    (hcol : col < last)
    (hlastCols : last ≤ next.size.cols)
    (herase : rowErase next row col last = true)
    (hskip : rowSkip prev next row col = false) :
    let ops := motion pen.pos row col ++ styleTransition pen.style defaultStyle ++ [.eraseLine]
    let t' := Term.run adv t ops
    (∀ j, j < next.size.cols →
        getCell (t'.grid.cells.getD row []) j = getCell (next.cells.getD row []) j) ∧
      (t'.grid.cells.getD row []).length = next.size.cols ∧
      rowOk (t'.grid.cells.getD row []) = true ∧
      t'.pen = defaultStyle ∧
      t'.pos = .known row col ∧
      styleOk t'.pen = true ∧
      tablesPrefix tables t'.tables ∧
      t'.grid.size = next.size ∧
      t'.grid.cells.length = t.grid.cells.length ∧
      (∀ other, other ≠ row →
        t'.grid.cells.getD other [] = t.grid.cells.getD other []) := by
  have hcolC : col < next.size.cols := Nat.lt_of_lt_of_le hcol hlastCols
  have hsf := rowSkip_false prev next row col hskip
  have htail : (cellAt next row col).kind ≠ .tail := hsf.2
  have hblankFrom := (rowErase_true next row col last herase).1
  have hrT : row < t.grid.size.rows := by
    rw [htsize]
    exact hr
  have hcT : col < t.grid.size.cols := by
    rw [htsize]
    exact hcolC
  have hready := erase_ready adv t row col hpenOk hrT hcT
  let moved := Term.run adv t (motion t.pos row col)
  let ready := Term.run adv moved (styleTransition moved.pen defaultStyle)
  have hmovePen : moved.pen = t.pen :=
    (rowPaint_after_move adv t row col hrT hcT).2.2.2
  have hreadyGrid : ready.grid = t.grid := hready.2.1
  have hreadyTables : ready.tables = t.tables := hready.2.2.1
  have hreadyPen : ready.pen = defaultStyle := hready.2.2.2
  have hreadyPos : ready.pos = .known row col := hready.1
  have hne : t.grid.cells.getD row [] ≠ [] := by
    intro hempty
    have : next.size.cols = 0 := by
      rw [← hinv.lenT, hempty]
      rfl
    have : next.size.cols ≥ 1 := (wf_unpack tables next hn).2.1
    omega
  have hlen : (t.grid.cells.getD row []).length = next.size.cols := hinv.lenT
  have hleft : leftCut (t.grid.cells.getD row []) col = false :=
    leftCut_false_of_inv _ _ _ col next.size.cols hinv hcolC
      (by simpa [cellAt_row] using htail)
  have hprefReady : tablesPrefix tables ready.tables := by
    rw [hreadyTables]
    exact hpref
  have hsizeReady : ready.grid.size = next.size := by
    rw [hreadyGrid, htsize]
  have hneR : ready.grid.cells.getD row [] ≠ [] := by
    rw [hreadyGrid]
    exact hne
  have hlenR : (ready.grid.cells.getD row []).length = next.size.cols := by
    rw [hreadyGrid]
    exact hlen
  have hokR : rowOk (ready.grid.cells.getD row []) = true := by
    rw [hreadyGrid]
    exact hinv.ok
  have hleftR : leftCut (ready.grid.cells.getD row []) col = false := by
    rw [hreadyGrid]
    exact hleft
  have herased :=
    eraseLine_sound adv tables next ready row col hn hcanon hprefReady hreadyPen hreadyPos
      hsizeReady hr hcolC hneR hlenR hokR hleftR
  let t' := Term.run adv ready [.eraseLine]
  have hrun :
      Term.run adv t (motion pen.pos row col ++ styleTransition pen.style defaultStyle ++ [.eraseLine]) =
        t' := by
    have hmoveOps : motion t.pos row col = motion pen.pos row col := by
      rw [hpos]
    rw [← hmoveOps, run_append, run_append]
    simp [t', ready, moved]
    rw [hmovePen, hpen]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hcell := herased.2.2.2.2.2.2.2.2
    rw [hrun]
    by_cases hjc : j < col
    · have hkeep := hcell.1 j hjc
      rw [hkeep, hreadyGrid]
      exact hinv.done j hjc
    · have hge : col ≤ j := Nat.le_of_not_gt hjc
      have hblank := hcell.2 j hge hj
      have hnext : cellAt next row j = blankCell :=
        blankFrom_blank next row j (Nat.le_trans hblankFrom hge) hj
      rw [hblank]
      simpa [cellAt_row] using hnext.symm
  · rw [hrun]
    exact herased.2.2.2.2.2.2.1
  · rw [hrun]
    exact herased.2.2.2.2.2.2.2.1
  · rw [hrun]
    exact herased.2.1
  · rw [hrun, herased.2.2.1, hreadyPos]
  · rw [hrun, herased.2.1]
    exact styleOk_default
  · rw [hrun]
    exact herased.2.2.2.2.1
  · rw [hrun]
    exact herased.1
  · rw [hrun, herased.2.2.2.1, hreadyGrid]
  · intro other hother
    rw [hrun]
    have h1 := herased.2.2.2.2.2.1 other hother
    rw [h1, hreadyGrid]

theorem rowInv_of_row_eq (prev next trow : Row) (last cols : Nat)
    (hok : rowOk trow = true) (hp : rowOk prev = true) (hn : rowOk next = true)
    (hlenT : trow.length = cols) (hlenP : prev.length = cols) (hlenN : next.length = cols)
    (hlast : last ≤ cols)
    (heq : ∀ j, j < cols → getCell trow j = getCell next j) :
    RowInv prev next trow last cols :=
  ⟨hok, hp, hn, hlenT, hlenP, hlenN,
    fun j hj => heq j (Nat.lt_of_lt_of_le hj hlast),
    fun j _ hj _ => heq j hj⟩

end Hemoterm

