import Hemoterm.Proofs.Inv

namespace Hemoterm

open Hemoterm.Grid
open Hemoterm.Style
open Hemoterm.Width

theorem paintCols_ge (tables : Tables) (prev next : Grid) (row last : Nat) (pen : Pen) (col : Nat)
    (h : col ≥ last) :
    paintCols tables prev next row last pen col = pen := by
  rw [paintCols]
  simp [h]

theorem paintCols_skip (tables : Tables) (prev next : Grid) (row last : Nat) (pen : Pen) (col : Nat)
    (hcol : ¬ col ≥ last) (hskip : rowSkip prev next row col = true) :
    paintCols tables prev next row last pen col =
      paintCols tables prev next row last pen (col + 1) := by
  rw [paintCols]
  simp [hcol, hskip]

theorem paintCols_erase (tables : Tables) (prev next : Grid) (row last : Nat) (pen : Pen) (col : Nat)
    (hcol : ¬ col ≥ last) (hskip : rowSkip prev next row col = false)
    (herase : rowErase next row col last = true) :
    paintCols tables prev next row last pen col =
      emitOps (setPen (moveTo pen row col) defaultStyle) [.eraseLine] := by
  rw [paintCols]
  simp [hcol, hskip, herase]

theorem paintCols_paint (tables : Tables) (prev next : Grid) (row last : Nat) (pen : Pen) (col : Nat)
    (hcol : ¬ col ≥ last) (hskip : rowSkip prev next row col = false)
    (herase : rowErase next row col last = false) :
    paintCols tables prev next row last pen col =
      paintCols tables prev next row last (rowPaint tables pen next row col) (col + 1) := by
  rw [paintCols]
  simp [hcol, hskip, herase]

theorem rowSkip_eq (prev next : Grid) (row col : Nat)
    (h : (cellAt next row col == cellAt prev row col) = true) :
    rowSkip prev next row col = true := by
  simp [rowSkip, h]

theorem rowSkip_tail (prev next : Grid) (row col : Nat)
    (h : (cellAt next row col).kind = .tail) :
    rowSkip prev next row col = true := by
  simp [rowSkip, h]

theorem rowSkip_false (prev next : Grid) (row col : Nat)
    (hskip : rowSkip prev next row col = false) :
    (cellAt next row col == cellAt prev row col) = false ∧
      (cellAt next row col).kind ≠ .tail := by
  unfold rowSkip at hskip
  simp at hskip
  exact ⟨by cases h : cellAt next row col == cellAt prev row col <;> simp_all,
    hskip.2⟩

theorem gridPaintOk_at (grid : Grid) (row col : Nat)
    (h : gridPaintOk grid = true) (hr : row < grid.cells.length)
    (hc : col < grid.cells[row].length) :
    cellWidthOk (cellAt grid row col) = true := by
  have hp : grid.cells.all rowPaintOk = true ∧ gridBreakOk grid = true := by
    simpa [gridPaintOk, Bool.and_eq_true] using h
  have hrow : rowPaintOk grid.cells[row] = true :=
    (List.all_eq_true.mp hp.1) _ (List.getElem_mem hr)
  have hmem : grid.cells[row][col] ∈ grid.cells[row] := List.getElem_mem hc
  have hok := (List.all_eq_true.mp hrow) _ hmem
  have hget : cellAt grid row col = grid.cells[row][col] := by
    simp [cellAt, List.getD, hr, getCell, hc]
  simpa [hget] using hok

theorem gridBreakOk_row (grid : Grid) (row : Nat)
    (h : gridPaintOk grid = true) (hr : row < grid.cells.length) :
    rowBreakOk grid.cells[row] = true := by
  have hp : grid.cells.all rowPaintOk = true ∧ gridBreakOk grid = true := by
    simpa [gridPaintOk, Bool.and_eq_true] using h
  exact (List.all_eq_true.mp hp.2) _ (List.getElem_mem hr)

theorem cell_safe_of_wf (tables : Tables) (grid : Grid) (row col : Nat)
    (hwf : Grid.wf tables grid = true)
    (hr : row < grid.size.rows) (hc : col < grid.size.cols)
    (hpaint : cellWidthOk (cellAt grid row col) = true)
    (htail : (cellAt grid row col).kind ≠ .tail) :
    unsafeScalar (Char.ofNat (cellAt grid row col).glyph) = false :=
  cellOk_scalar_safe tables _ (cell_ok_at tables grid row col hwf hr hc) htail
    (cellWidthOk_scalar _ hpaint htail).1

structure RowInv (prev next trow : Row) (k cols : Nat) : Prop where
  ok : rowOk trow = true
  prevOk : rowOk prev = true
  nextOk : rowOk next = true
  lenT : trow.length = cols
  lenP : prev.length = cols
  lenN : next.length = cols
  done : ∀ j, j < k → getCell trow j = getCell next j
  rest : ∀ j, k ≤ j → j < cols → getCell prev j = getCell next j → getCell trow j = getCell next j

theorem rowInv_init (prev next : Row) (cols : Nat)
    (hp : rowOk prev = true) (hn : rowOk next = true)
    (hplen : prev.length = cols) (hnlen : next.length = cols) :
    RowInv prev next prev 0 cols :=
  ⟨hp, hp, hn, hplen, hplen, hnlen, (fun _ h => (Nat.not_lt_zero _ h).elim),
    fun _ _ _ he => he⟩

theorem applyWrite_known_rowOk (adv : Adversary) (t : Term) (row col : Nat) (c : Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hok : rowOk (t.grid.cells.getD row []) = true)
    (hs : unsafeScalar c = false)
    (hw0 : clusterWidth (String.singleton c) ≠ 0)
    (hwide : ¬ (putWidth (String.singleton c) = 2 ∧ col + 1 ≥ t.grid.size.cols))
    (hcont : Hemoterm.Grapheme.continuesCluster t.pending c = false) :
    rowOk ((applyWrite adv t c).grid.cells.getD row []) = true := by
  have hrow := applyWrite_known_row adv t row col c hp hr hc hne hlen hs hw0 hwide hcont
  rw [hrow]
  have hwidth : putWidth (String.singleton c) = 1 ∨ putWidth (String.singleton c) = 2 :=
    putWidth_one_or_two _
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
  exact writeRow_ok adv (internStyle t.tables t.pen).1 (t.grid.cells.getD row [])
    t.step row col (putWidth (String.singleton c)) c.toNat (internStyle t.tables t.pen).2
    hok hwidth hfit

theorem rowPaint_run_keep (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen) (next : Grid)
    (row col i : Nat)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hsafe : unsafeScalar (Char.ofNat (cellAt next row col).glyph) = false)
    (hi : i < (t.grid.cells.getD row []).length)
    (hic : i ≠ col)
    (hit : ¬ (cellWidth (cellAt next row col) = 2 ∧ i = col + 1))
    (hiL : ¬ (leftCut (t.grid.cells.getD row []) col = true ∧ i + 1 = col))
    (hiR : ¬ (rightCut (t.grid.cells.getD row []) col (cellWidth (cellAt next row col)) = true ∧
      i = col + cellWidth (cellAt next row col)))
    (hreadyPend : pendingReady t next row col) :
    getCell
        ((Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.getD
          row [])
        i =
      getCell (t.grid.cells.getD row []) i := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos hpaint htail]
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  have hready := rowPaint_ready adv t tables next row col hsize hr hc hpenOk hn hstyles htail
  dsimp at hready
  have hwidth := cellWidthOk_scalar (cellAt next row col) hpaint htail
  have hnorm : normalize (String.singleton (Char.ofNat (cellAt next row col).glyph)) =
      String.singleton (Char.ofNat (cellAt next row col).glyph) :=
    normalize_scalar _ hsafe hwidth.2.2.1
  have hput : putWidth (String.singleton (Char.ofNat (cellAt next row col).glyph)) =
      cellWidth (cellAt next row col) := by
    have := hwidth.2.2.2
    rwa [hnorm] at this
  have hwide : ¬ (putWidth (String.singleton (Char.ofNat (cellAt next row col).glyph)) = 2 ∧
      col + 1 ≥
        (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition (Term.run adv t (motion t.pos row col)).pen
            (styleAt tables (cellAt next row col).style))).grid.size.cols) := by
    intro h
    have hlead : (cellAt next row col).kind = .lead := by
      have hw2 : cellWidth (cellAt next row col) = 2 := by
        rw [← hput]
        exact h.1
      simp [cellWidth] at hw2
      cases hk : (cellAt next row col).kind with
      | tail => cases htail hk
      | narrow => simp [hk] at hw2
      | lead => rfl
    have hfit := lead_fits tables next row col hn hr hc hlead
    have : col + 1 <
        (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition (Term.run adv t (motion t.pos row col)).pen
            (styleAt tables (cellAt next row col).style))).grid.size.cols := by
      rw [hready.2.1, hsize]
      exact hfit
    omega
  simp [run_write_grid]
  have hkeep := applyWrite_known_keep adv
    (Term.run adv (Term.run adv t (motion t.pos row col))
      (styleTransition (Term.run adv t (motion t.pos row col)).pen
        (styleAt tables (cellAt next row col).style)))
    row col (Char.ofNat (cellAt next row col).glyph) i
    hready.1
    (by rw [hready.2.1, hsize]; exact hr)
    (by rw [hready.2.1, hsize]; exact hc)
    (by simpa [hready.2.1] using hne)
    (by rw [hready.2.1]; exact hlen)
    hsafe hwidth.2.2.1 hwide
    (by simpa [hready.2.1] using hi)
    hic
    (by simpa [hput] using hit)
    (by simpa [hready.2.1] using hiL)
    (by simpa [hready.2.1, hput] using hiR)
    (ready_no_continue adv t row col (styleAt tables (cellAt next row col).style)
      (Char.ofNat (cellAt next row col).glyph)
      (pendingReady_hpend t next row col hreadyPend hc htail))
  simpa [hready.2.1] using hkeep

theorem tail_eq_of_lead (row : Row) (col : Nat)
    (hok : rowOk row = true) (hc : col < row.length)
    (hlead : (getCell row col).kind = .lead) :
    getCell row (col + 1) =
      { glyph := 0, style := (getCell row col).style, kind := .tail } := by
  have h := rowOk_lead row col hok hc hlead
  cases hcell : getCell row (col + 1) with
  | mk glyph style kind =>
    have hk : kind = .tail := by
      have := h.2.1
      rw [hcell] at this
      exact this
    have hg : glyph = 0 := by
      have := h.2.2.1
      rw [hcell] at this
      exact this
    have hs : style = (getCell row col).style := by
      have := h.2.2.2
      rw [hcell] at this
      exact this
    simp [hk, hg, hs]

theorem rowInv_skip_eq (prev next trow : Row) (k cols : Nat)
    (h : RowInv prev next trow k cols)
    (hk : k < cols)
    (he : getCell next k = getCell prev k) :
    RowInv prev next trow (k + 1) cols := by
  refine ⟨h.ok, h.prevOk, h.nextOk, h.lenT, h.lenP, h.lenN, ?_, ?_⟩
  · intro j hj
    cases Nat.lt_succ_iff_lt_or_eq.mp hj with
    | inl hlt => exact h.done j hlt
    | inr heq =>
      subst heq
      have := h.rest j (Nat.le_refl _) hk he.symm
      exact this
  · intro j hj hjc heq
    exact h.rest j (Nat.le_of_succ_le hj) hjc heq

theorem rowInv_skip_tail (prev next trow : Row) (k cols : Nat)
    (h : RowInv prev next trow k cols)
    (hk : k < cols)
    (htail : (getCell next k).kind = .tail) :
    RowInv prev next trow (k + 1) cols := by
  have hkpos : k > 0 := (rowOk_tail next k h.nextOk (by rw [h.lenN]; exact hk) htail).1
  have hleadN : (getCell next (k - 1)).kind = .lead :=
    (rowOk_tail next k h.nextOk (by rw [h.lenN]; exact hk) htail).2
  have hdone : getCell trow (k - 1) = getCell next (k - 1) :=
    h.done (k - 1) (by omega)
  have hleadT : (getCell trow (k - 1)).kind = .lead := by
    simpa [hdone] using hleadN
  have htailT : (getCell trow k).kind = .tail :=
    (rowOk_lead trow (k - 1) h.ok (by rw [h.lenT]; omega) hleadT).2.1
    |> fun ht => by
      have : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.succ_le_of_lt hkpos)
      simpa [this] using ht
  have htEq := tail_eq_of_lead trow (k - 1) h.ok (by rw [h.lenT]; omega) hleadT
  have hnEq := tail_eq_of_lead next (k - 1) h.nextOk (by rw [h.lenN]; omega) hleadN
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.succ_le_of_lt hkpos)
  refine ⟨h.ok, h.prevOk, h.nextOk, h.lenT, h.lenP, h.lenN, ?_, ?_⟩
  · intro j hj
    cases Nat.lt_succ_iff_lt_or_eq.mp hj with
    | inl hlt => exact h.done j hlt
    | inr heq =>
      subst heq
      rw [← hk1, htEq, hnEq, hdone]
  · intro j hj hjc heq
    exact h.rest j (Nat.le_of_succ_le hj) hjc heq

theorem paint_not_tail (prev next trow : Row) (k cols : Nat)
    (h : RowInv prev next trow k cols)
    (hk : k < cols)
    (htailN : (getCell next k).kind ≠ .tail) :
    (getCell trow k).kind ≠ .tail := by
  intro htail
  cases k with
  | zero =>
    have := rowOk_tail trow 0 h.ok (by rw [h.lenT]; exact hk) htail
    omega
  | succ i =>
    have hleadT := (rowOk_tail trow (i + 1) h.ok (by rw [h.lenT]; exact hk) htail).2
    have hdone := h.done i (by omega)
    have hleadN : (getCell next i).kind = .lead := by
      simpa [hdone] using hleadT
    have htailN' : (getCell next (i + 1)).kind = .tail :=
      (rowOk_lead next i h.nextOk (by rw [h.lenN]; omega) hleadN).2.1
    exact htailN htailN'

theorem leftCut_false_of_inv (prev next trow : Row) (k cols : Nat)
    (h : RowInv prev next trow k cols)
    (hk : k < cols)
    (htailN : (getCell next k).kind ≠ .tail) :
    leftCut trow k = false := by
  cases hcut : leftCut trow k with
  | false => rfl
  | true =>
    have ht := (leftCut_true trow k).1 hcut
    exact (paint_not_tail prev next trow k cols h hk htailN ht.2).elim

theorem right_damage_ne (prev next trow : Row) (k cols width : Nat)
    (h : RowInv prev next trow k cols)
    (hk : k < cols)
    (hw : width = 1 ∨ width = 2)
    (hwidthN : cellWidth (getCell next k) = width)
    (htailNext : (getCell next k).kind ≠ .tail)
    (hcut : rightCut trow k width = true) :
    getCell prev (k + width) ≠ getCell next (k + width) := by
  intro heq
  have ht := (rightCut_true trow k width).1 hcut
  have hleadT : (getCell trow (k + width - 1)).kind = .lead := ht.2
  have hidx : k + width - 1 + 1 = k + width := by
    cases hw <;> omega
  have htailT : (getCell trow (k + width)).kind = .tail := by
    have := (rowOk_lead trow (k + width - 1) h.ok
      (by
        have := ht.1
        rw [h.lenT] at this
        omega)
      hleadT).2.1
    simpa [hidx] using this
  have hbound : k + width < cols := by
    have := ht.1
    rw [h.lenT] at this
    exact this
  have hrest : getCell trow (k + width) = getCell next (k + width) :=
    h.rest (k + width) (by omega) hbound heq
  have htailN : (getCell next (k + width)).kind = .tail := by
    simpa [hrest] using htailT
  cases hw with
  | inl h1 =>
    subst h1
    have hn : (getCell next k).kind = .narrow := by
      cases hknd : (getCell next k).kind with
      | tail => cases htailNext hknd
      | lead =>
        have : cellWidth (getCell next k) = 2 := by simp [cellWidth, hknd]
        omega
      | narrow => rfl
    have hnot := (rowOk_narrow next k h.nextOk (by rw [h.lenN]; exact hk) hn).2
    have hlt : k + 1 < next.length := by
      rw [h.lenN]
      exact hbound
    cases hnot with
    | inl hlast =>
      rw [h.lenN] at hlast
      omega
    | inr hnt =>
      exact hnt (by simpa using htailN)
  | inr h2 =>
    subst h2
    have hleadN : (getCell next k).kind = .lead := by
      cases hknd : (getCell next k).kind with
      | tail => cases htailNext hknd
      | narrow =>
        have : cellWidth (getCell next k) = 1 := by simp [cellWidth, hknd]
        omega
      | lead => rfl
    have htail1 : (getCell next (k + 1)).kind = .tail :=
      (rowOk_lead next k h.nextOk (by rw [h.lenN]; exact hk) hleadN).2.1
    have hnext2 : k + 2 < next.length := by
      rw [h.lenN]
      exact hbound
    have hlead2 : (getCell next (k + 1)).kind = .lead :=
      (rowOk_tail next (k + 2) h.nextOk hnext2 (by simpa using htailN)).2
    rw [htail1] at hlead2
    cases hlead2

theorem cellWidth_one_or_two (cell : Cell) :
    cellWidth cell = 1 ∨ cellWidth cell = 2 := by
  unfold cellWidth
  split <;> simp

theorem rowInv_paint (prev next trow trow' : Row) (k cols : Nat)
    (h : RowInv prev next trow k cols)
    (hk : k < cols)
    (htailN : (getCell next k).kind ≠ .tail)
    (hok' : rowOk trow' = true)
    (hlen' : trow'.length = cols)
    (hcell : getCell trow' k = getCell next k)
    (htailW : cellWidth (getCell next k) = 2 →
      getCell trow' (k + 1) = getCell next (k + 1))
    (hkeep : ∀ i, i < cols → i ≠ k →
      ¬ (cellWidth (getCell next k) = 2 ∧ i = k + 1) →
      ¬ (rightCut trow k (cellWidth (getCell next k)) = true ∧
        i = k + cellWidth (getCell next k)) →
      getCell trow' i = getCell trow i) :
    RowInv prev next trow' (k + 1) cols := by
  have hw := cellWidth_one_or_two (getCell next k)
  have hleft := leftCut_false_of_inv prev next trow k cols h hk htailN
  refine ⟨hok', h.prevOk, h.nextOk, hlen', h.lenP, h.lenN, ?_, ?_⟩
  · intro j hj
    cases Nat.lt_succ_iff_lt_or_eq.mp hj with
    | inl hlt =>
      have hne : j ≠ k := Nat.ne_of_lt hlt
      have hnt : ¬ (cellWidth (getCell next k) = 2 ∧ j = k + 1) := by omega
      have hnr : ¬ (rightCut trow k (cellWidth (getCell next k)) = true ∧
          j = k + cellWidth (getCell next k)) := by
        intro hr
        cases hw <;> omega
      have hkeepj := hkeep j (Nat.lt_trans hlt hk) hne hnt hnr
      rw [hkeepj]
      exact h.done j hlt
    | inr heq =>
      subst heq
      exact hcell
  · intro j hj hjc heq
    by_cases hwide : cellWidth (getCell next k) = 2 ∧ j = k + 1
    · rw [hwide.2]
      exact htailW hwide.1
    · by_cases hright : rightCut trow k (cellWidth (getCell next k)) = true ∧
          j = k + cellWidth (getCell next k)
      · have hne := right_damage_ne prev next trow k cols (cellWidth (getCell next k))
          h hk hw rfl htailN hright.1
        rw [hright.2] at heq
        exact (hne heq).elim
      · have hne : j ≠ k := by omega
        have hkeepj := hkeep j hjc hne hwide hright
        rw [hkeepj]
        exact h.rest j (Nat.le_of_succ_le hj) hjc heq

theorem paintText_size (adv : Adversary) (t : Term) (row col : Nat) (text : String) :
    (paintText adv t row col text).grid.size = t.grid.size := by
  unfold paintText
  exact paintCell_size _ _ _ _ _ _ _

theorem applyWrite_size (adv : Adversary) (t : Term) (c : Char) :
    (applyWrite adv t c).grid.size = t.grid.size := by
  unfold applyWrite
  by_cases hcont : Hemoterm.Grapheme.continuesCluster t.pending c = true
  · simp [hcont]
    exact paintText_size adv t t.clusterRow t.clusterCol _
  · have hfalse : Hemoterm.Grapheme.continuesCluster t.pending c = false := by
      cases h : Hemoterm.Grapheme.continuesCluster t.pending c <;> simp_all
    simp [hfalse]
    by_cases hb : t.rowOf ≥ t.grid.size.rows ∨ t.colOf adv ≥ t.grid.size.cols
    · simp [hb]
    · simp [hb]
      exact paintText_size adv t t.rowOf (t.colOf adv) (String.singleton c)

theorem rowPaint_run_size (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen) (next : Grid)
    (row col : Nat)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail) :
    (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.size =
      t.grid.size := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos hpaint htail]
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  have hmoveGrid : (Term.run adv t (motion t.pos row col)).grid = t.grid :=
    run_motion_grid adv t row col
  have hstyleGrid :
      (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition (Term.run adv t (motion t.pos row col)).pen
            (styleAt tables (cellAt next row col).style))).grid =
        (Term.run adv t (motion t.pos row col)).grid :=
    run_style_grid adv _ _
  simp [run_write_grid, applyWrite_size, hstyleGrid, hmoveGrid]

theorem rowPaint_run_pos (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen) (next : Grid)
    (row col : Nat)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (_hne : t.grid.cells.getD row [] ≠ [])
    (_hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hsafe : unsafeScalar (Char.ofNat (cellAt next row col).glyph) = false)
    (hreadyPend : pendingReady t next row col) :
    (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).pos =
      (rowPaint tables pen next row col).pos := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos hpaint htail]
  have hready := rowPaint_ready adv t tables next row col hsize hr hc hpenOk hn hstyles htail
  dsimp at hready
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  have hwidth := cellWidthOk_scalar (cellAt next row col) hpaint htail
  have hnorm : normalize (String.singleton (Char.ofNat (cellAt next row col).glyph)) =
      String.singleton (Char.ofNat (cellAt next row col).glyph) :=
    normalize_scalar _ hsafe hwidth.2.2.1
  have hput : putWidth (String.singleton (Char.ofNat (cellAt next row col).glyph)) =
      cellWidth (cellAt next row col) := by
    have := hwidth.2.2.2
    rwa [hnorm] at this
  have hwide : ¬ (putWidth (String.singleton (Char.ofNat (cellAt next row col).glyph)) = 2 ∧
      col + 1 ≥
        (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition (Term.run adv t (motion t.pos row col)).pen
            (styleAt tables (cellAt next row col).style))).grid.size.cols) := by
    intro h
    have hlead : (cellAt next row col).kind = .lead := by
      have hw2 : cellWidth (cellAt next row col) = 2 := by
        rw [← hput]
        exact h.1
      simp [cellWidth] at hw2
      cases hk : (cellAt next row col).kind with
      | tail => cases htail hk
      | narrow => simp [hk] at hw2
      | lead => rfl
    have hfit := lead_fits tables next row col hn hr hc hlead
    have : col + 1 <
        (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition (Term.run adv t (motion t.pos row col)).pen
            (styleAt tables (cellAt next row col).style))).grid.size.cols := by
      rw [hready.2.1, hsize]
      exact hfit
    omega
  simp [run_write_pos]
  have hposW := applyWrite_known_pos adv
    (Term.run adv (Term.run adv t (motion t.pos row col))
      (styleTransition (Term.run adv t (motion t.pos row col)).pen
        (styleAt tables (cellAt next row col).style)))
    row col (Char.ofNat (cellAt next row col).glyph)
    hready.1
    (by rw [hready.2.1, hsize]; exact hr)
    (by rw [hready.2.1, hsize]; exact hc)
    hsafe hwidth.2.2.1 hwide
    (ready_no_continue adv t row col (styleAt tables (cellAt next row col).style)
      (Char.ofNat (cellAt next row col).glyph)
      (pendingReady_hpend t next row col hreadyPend hc htail))
  have hstable := stableCell_scalar tables (cellAt next row col) hwidth.1
  have htrust := cursorTrust_eq_afterWrite tables
    (Term.run adv (Term.run adv t (motion t.pos row col))
      (styleTransition (Term.run adv t (motion t.pos row col)).pen
        (styleAt tables (cellAt next row col).style)))
    row col (cellAt next row col) hput.symm hstable hready.1
  have hcols :
      (Term.run adv (Term.run adv t (motion t.pos row col))
        (styleTransition (Term.run adv t (motion t.pos row col)).pen
          (styleAt tables (cellAt next row col).style))).grid.size.cols = next.size.cols := by
    rw [hready.2.1, hsize]
  rw [hposW, ← htrust, hcols]
  simp [rowPaint]

theorem rowInv_finish (prev next trow : Row) (last cols : Nat)
    (h : RowInv prev next trow last cols)
    (hlast : ∀ j, last ≤ j → j < cols → getCell prev j = getCell next j) :
    ∀ j, j < cols → getCell trow j = getCell next j := by
  intro j hj
  by_cases hlt : j < last
  · exact h.done j hlt
  · exact h.rest j (Nat.le_of_not_gt hlt) hj (hlast j (Nat.le_of_not_gt hlt) hj)

theorem paintCell_row_length (t : Term) (row col width glyph styleIx other : Nat)
    (adv : Adversary) :
    ((paintCell t row col width glyph styleIx adv).grid.cells.getD other []).length =
      (t.grid.cells.getD other []).length := by
  by_cases hother : other = row
  · subst hother
    cases hcells : t.grid.cells.getD other [] with
    | nil =>
      have hsame : paintCell t other col width glyph styleIx adv = t := by
        unfold paintCell
        rw [hcells]
      rw [hsame, hcells]
    | cons head rest =>
      by_cases hfit : col + width ≤ (head :: rest).length
      · have hne : t.grid.cells.getD other [] ≠ [] := by
          intro hempty
          rw [hcells] at hempty
          cases hempty
        have hfit' : col + width ≤ (t.grid.cells.getD other []).length := by
          rw [hcells]
          exact hfit
        rw [paintCell_row t other col width glyph styleIx adv hne hfit', writeRow_length, hcells]
      · have hsame : paintCell t other col width glyph styleIx adv = t := by
          unfold paintCell
          rw [hcells]
          have hlt : rest.length + 1 < col + width := by
            have : (head :: rest).length = rest.length + 1 := rfl
            omega
          simp [hlt]
        rw [hsame, hcells]
  · rw [paintCell_other_row t row col width glyph styleIx other adv hother]

theorem paintText_row_length (adv : Adversary) (t : Term) (row col : Nat) (text : String)
    (other : Nat) :
    ((paintText adv t row col text).grid.cells.getD other []).length =
      (t.grid.cells.getD other []).length := by
  unfold paintText
  exact paintCell_row_length _ _ _ _ _ _ other adv

theorem applyWrite_row_length (adv : Adversary) (t : Term) (c : Char) (row : Nat) :
    ((applyWrite adv t c).grid.cells.getD row []).length =
      (t.grid.cells.getD row []).length := by
  unfold applyWrite
  by_cases hcont : Hemoterm.Grapheme.continuesCluster t.pending c = true
  · simp [hcont]
    exact paintText_row_length adv t t.clusterRow t.clusterCol _ row
  · have hfalse : Hemoterm.Grapheme.continuesCluster t.pending c = false := by
      cases h : Hemoterm.Grapheme.continuesCluster t.pending c <;> simp_all
    simp [hfalse]
    by_cases hb : t.rowOf ≥ t.grid.size.rows ∨ t.colOf adv ≥ t.grid.size.cols
    · simp [hb]
    · simp [hb]
      exact paintText_row_length adv t t.rowOf (t.colOf adv) (String.singleton c) row

theorem rowPaint_run_length (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen) (next : Grid)
    (row col other : Nat)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail) :
    ((Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.getD
        other []).length =
      (t.grid.cells.getD other []).length := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos hpaint htail]
  have hmoveGrid : (Term.run adv t (motion t.pos row col)).grid = t.grid :=
    run_motion_grid adv t row col
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  have hreadyGrid :
      (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition t.pen (styleAt tables (cellAt next row col).style))).grid =
        t.grid := by
    rw [← hmovePen, run_style_grid, hmoveGrid]
  simp [run_write_grid]
  change
      ((applyWrite adv
            (Term.run adv (Term.run adv t (motion t.pos row col))
              (styleTransition t.pen (styleAt tables (cellAt next row col).style)))
            (Char.ofNat (cellAt next row col).glyph)).grid.cells.getD other []).length =
        (t.grid.cells.getD other []).length
  rw [applyWrite_row_length, hreadyGrid]

theorem rowPaint_run_rowOk (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen) (next : Grid)
    (row col : Nat)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hok : rowOk (t.grid.cells.getD row []) = true)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hsafe : unsafeScalar (Char.ofNat (cellAt next row col).glyph) = false)
    (hreadyPend : pendingReady t next row col) :
    rowOk
        ((Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.getD
          row []) =
      true := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos hpaint htail]
  have hready := rowPaint_ready adv t tables next row col hsize hr hc hpenOk hn hstyles htail
  dsimp at hready
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  have hwidth := cellWidthOk_scalar (cellAt next row col) hpaint htail
  have hnorm : normalize (String.singleton (Char.ofNat (cellAt next row col).glyph)) =
      String.singleton (Char.ofNat (cellAt next row col).glyph) :=
    normalize_scalar _ hsafe hwidth.2.2.1
  have hput : putWidth (String.singleton (Char.ofNat (cellAt next row col).glyph)) =
      cellWidth (cellAt next row col) := by
    have := hwidth.2.2.2
    rwa [hnorm] at this
  have hwide : ¬ (putWidth (String.singleton (Char.ofNat (cellAt next row col).glyph)) = 2 ∧
      col + 1 ≥
        (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition (Term.run adv t (motion t.pos row col)).pen
            (styleAt tables (cellAt next row col).style))).grid.size.cols) := by
    intro h
    have hlead : (cellAt next row col).kind = .lead := by
      have hw2 : cellWidth (cellAt next row col) = 2 := by
        rw [← hput]
        exact h.1
      simp [cellWidth] at hw2
      cases hk : (cellAt next row col).kind with
      | tail => cases htail hk
      | narrow => simp [hk] at hw2
      | lead => rfl
    have hfit := lead_fits tables next row col hn hr hc hlead
    have : col + 1 <
        (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition (Term.run adv t (motion t.pos row col)).pen
            (styleAt tables (cellAt next row col).style))).grid.size.cols := by
      rw [hready.2.1, hsize]
      exact hfit
    omega
  simp [run_write_grid]
  exact applyWrite_known_rowOk adv
    (Term.run adv (Term.run adv t (motion t.pos row col))
      (styleTransition (Term.run adv t (motion t.pos row col)).pen
        (styleAt tables (cellAt next row col).style)))
    row col (Char.ofNat (cellAt next row col).glyph)
    hready.1
    (by rw [hready.2.1, hsize]; exact hr)
    (by rw [hready.2.1, hsize]; exact hc)
    (by simpa [hready.2.1] using hne)
    (by rw [hready.2.1]; exact hlen)
    (by simpa [hready.2.1] using hok)
    hsafe hwidth.2.2.1 hwide
    (ready_no_continue adv t row col (styleAt tables (cellAt next row col).style)
      (Char.ofNat (cellAt next row col).glyph)
      (pendingReady_hpend t next row col hreadyPend hc htail))

theorem rowPaint_run_prefix (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen) (next : Grid)
    (row col : Nat)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail)
    (base : Tables) (hp : tablesPrefix base t.tables) :
    tablesPrefix base
      (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).tables := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos hpaint htail]
  have hmoveTables : (Term.run adv t (motion t.pos row col)).tables = t.tables :=
    run_tables_motion adv t _ (motion_ops t.pos row col)
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  have hstyleTables :
      (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition t.pen (styleAt tables (cellAt next row col).style))).tables =
        (Term.run adv t (motion t.pos row col)).tables := by
    rw [← hmovePen]
    exact run_tables_motion adv _ _ (styleTransition_ops _ _)
  simp [run_write_tables]
  have hp' : tablesPrefix base
      (Term.run adv (Term.run adv t (motion t.pos row col))
        (styleTransition t.pen (styleAt tables (cellAt next row col).style))).tables := by
    rw [hstyleTables, hmoveTables]
    exact hp
  exact applyWrite_prefix_of adv _ _ base hp'

theorem rowLast_le (prev next : Grid) (row : Nat) :
    rowLast prev next row ≤ next.size.cols := by
  rw [rowLast_eq_walk]
  exact lastWalk_le prev next row next.size.cols 0 0 (Nat.zero_le _)

theorem rowLast_agree (prev next : Grid) (row j : Nat)
    (hj : rowLast prev next row ≤ j) (hjc : j < next.size.cols) :
    cellAt prev row j = cellAt next row j := by
  rw [rowLast_eq_walk] at hj
  exact lastWalk_eq' prev next row next.size.cols 0 0 j hj hjc (Nat.zero_le _)

theorem next_paint_ok (tables : Tables) (next : Grid) (row col : Nat)
    (hwf : Grid.wf tables next = true)
    (hpaint : gridPaintOk next = true)
    (hr : row < next.size.rows) (hc : col < next.size.cols) :
    cellWidthOk (cellAt next row col) = true := by
  have hlen : next.cells.length = next.size.rows := (wf_unpack tables next hwf).2.2.2.2.1
  have hrow : row < next.cells.length := by omega
  have hcols : next.cells[row].length = next.size.cols := by
    have hmem : next.cells[row] ∈ next.cells := List.getElem_mem hrow
    exact ((wf_unpack tables next hwf).2.2.2.2.2.1 _ hmem).1
  exact gridPaintOk_at next row col hpaint hrow (by omega)

theorem rowPaint_extends (tables : Tables) (pen : Pen) (next : Grid) (row col : Nat) :
    ∃ extra, (rowPaint tables pen next row col).ops = pen.ops ++ extra :=
  ⟨motion pen.pos row col ++
      styleTransition pen.style (styleAt tables (cellAt next row col).style) ++
      (glyphChars tables (cellAt next row col).glyph).map Op.write,
    by
      rw [rowPaint_ops]
      simp [List.append_assoc]⟩

theorem paintCols_extends (tables : Tables) (prev next : Grid) (row last : Nat) :
    ∀ n pen col, last - col = n →
      ∃ extra, (paintCols tables prev next row last pen col).ops = pen.ops ++ extra := by
  intro n
  induction n with
  | zero =>
    intro pen col h
    have hge : col ≥ last := by omega
    rw [paintCols_ge tables prev next row last pen col hge]
    exact ⟨[], by simp⟩
  | succ n ih =>
    intro pen col h
    by_cases hge : col ≥ last
    · rw [paintCols_ge tables prev next row last pen col hge]
      exact ⟨[], by simp⟩
    · by_cases hskip : rowSkip prev next row col = true
      · rw [paintCols_skip tables prev next row last pen col hge hskip]
        exact ih pen (col + 1) (by omega)
      · have hskip' : rowSkip prev next row col = false := by
          cases hs : rowSkip prev next row col <;> simp_all
        by_cases herase : rowErase next row col last = true
        · rw [paintCols_erase tables prev next row last pen col hge hskip' herase]
          refine ⟨motion pen.pos row col ++ styleTransition pen.style defaultStyle ++ [.eraseLine], ?_⟩
          simp [emitOps, setPen, moveTo, List.append_assoc]
        · have herase' : rowErase next row col last = false := by
            cases he : rowErase next row col last <;> simp_all
          rw [paintCols_paint tables prev next row last pen col hge hskip' herase']
          obtain ⟨mid, hmid⟩ := rowPaint_extends tables pen next row col
          obtain ⟨extra, hextra⟩ :=
            ih (rowPaint tables pen next row col) (col + 1) (by omega)
          refine ⟨mid ++ extra, ?_⟩
          rw [hextra, hmid, List.append_assoc]

theorem rowSkip_eq_cells (prev next : Grid) (row col : Nat)
    (he : cellAt next row col = cellAt prev row col) :
    rowSkip prev next row col = true := by
  apply rowSkip_eq
  simp [he]

theorem rowSkip_tail_cell (prev next : Grid) (row col : Nat)
    (ht : (cellAt next row col).kind = .tail) :
    rowSkip prev next row col = true :=
  rowSkip_tail prev next row col ht

end Hemoterm

