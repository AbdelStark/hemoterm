import Hemoterm.Proofs.PaintCols

namespace Hemoterm

open Hemoterm.Grid
open Hemoterm.Style
open Hemoterm.Width

theorem cells_getD_eq (grid : Grid) (row : Nat) (h : row < grid.cells.length) :
    grid.cells.getD row [] = grid.cells[row] := by
  simp [List.getD, h]

theorem row_of_wf (tables : Tables) (grid : Grid) (row : Nat)
    (hwf : Grid.wf tables grid = true) (hr : row < grid.size.rows) :
    (grid.cells.getD row []).length = grid.size.cols ∧
      rowOk (grid.cells.getD row []) = true ∧
      grid.cells.getD row [] ≠ [] := by
  have hp := wf_unpack tables grid hwf
  have hlen : grid.cells.length = grid.size.rows := hp.2.2.2.2.1
  have hrow : row < grid.cells.length := by omega
  have hmem : grid.cells[row] ∈ grid.cells := List.getElem_mem hrow
  have hinfo := hp.2.2.2.2.2.1 _ hmem
  have hget := cells_getD_eq grid row hrow
  have hcols : grid.size.cols ≥ 1 := hp.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hget]
    exact hinfo.1
  · rw [hget]
    exact hinfo.2.1
  · intro hempty
    have hlen0 : (grid.cells.getD row []).length = 0 := by
      rw [hempty]
      rfl
    have : grid.size.cols = 0 := by
      rw [← hinfo.1, ← hget, hlen0]
    omega

theorem styleAt_cell_ok (tables : Tables) (next : Grid) (row col : Nat)
    (hwf : Grid.wf tables next = true) (hs : stylesOk tables = true)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (htail : (cellAt next row col).kind ≠ .tail) :
    styleOk (styleAt tables (cellAt next row col).style) = true :=
  rowPaint_style_ok tables next row col hwf hs hr hc htail

theorem rowPaint_style (tables : Tables) (pen : Pen) (next : Grid) (row col : Nat) :
    (rowPaint tables pen next row col).style =
      styleAt tables (cellAt next row col).style := by
  simp [rowPaint, moveTo, setPen, emitOps]

theorem rowPaint_pos_eq (tables : Tables) (pen : Pen) (next : Grid) (row col : Nat) :
    (rowPaint tables pen next row col).pos =
      cursorTrust tables next.size.cols row col (cellAt next row col) := by
  simp [rowPaint]

theorem paintCell_cells_length (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary) :
    (paintCell t row col width glyph styleIx adv).grid.cells.length = t.grid.cells.length := by
  unfold paintCell
  cases t.grid.cells.getD row [] with
  | nil => rfl
  | cons head rest =>
    by_cases hfit : col + width > (head :: rest).length
    · have hlt : rest.length + 1 < col + width := by
        have : (head :: rest).length = rest.length + 1 := rfl
        omega
      simp [hlt]
    · have hlt : ¬ rest.length + 1 < col + width := by
        have : (head :: rest).length = rest.length + 1 := rfl
        omega
      simp [hlt, setRow_length]

theorem applyWrite_cells_length (adv : Adversary) (t : Term) (c : Char) :
    (applyWrite adv t c).grid.cells.length = t.grid.cells.length := by
  unfold applyWrite
  by_cases hb : t.rowOf ≥ t.grid.size.rows ∨ t.colOf adv ≥ t.grid.size.cols
  · simp [hb]
  · simp [hb]
    exact paintCell_cells_length _ _ _ _ _ _ _

theorem rowPaint_run_cells_length (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col : Nat)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail) :
    (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.length =
      t.grid.cells.length := by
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
      (applyWrite adv
          (Term.run adv (Term.run adv t (motion t.pos row col))
            (styleTransition t.pen (styleAt tables (cellAt next row col).style)))
          (Char.ofNat (cellAt next row col).glyph)).grid.cells.length =
        t.grid.cells.length
  rw [applyWrite_cells_length, hreadyGrid]

theorem paintCols_sound (adv : Adversary) (tables : Tables) (prev next : Grid)
    (row last : Nat)
    (_hp : Grid.wf tables prev = true)
    (hn : Grid.wf tables next = true)
    (hcanon : stylesCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hpaint : gridPaintOk next = true)
    (_hsize : prev.size = next.size)
    (hr : row < next.size.rows)
    (hlast : last = rowLast prev next row)
    (hnoerase : ∀ col, col < last → rowErase next row col last = false) :
    ∀ n t pen col,
      last - col = n →
      col ≤ last →
      t.grid.size = next.size →
      t.pen = pen.style →
      t.pos = pen.pos →
      styleOk t.pen = true →
      tablesPrefix tables t.tables →
      RowInv (prev.cells.getD row []) (next.cells.getD row [])
        (t.grid.cells.getD row []) col next.size.cols →
      let pen' := paintCols tables prev next row last pen col
      let t' := Term.run adv t (pen'.ops.drop pen.ops.length)
      RowInv (prev.cells.getD row []) (next.cells.getD row [])
          (t'.grid.cells.getD row []) last next.size.cols ∧
        t'.pen = pen'.style ∧
        t'.pos = pen'.pos ∧
        styleOk t'.pen = true ∧
        tablesPrefix tables t'.tables ∧
        t'.grid.size = next.size ∧
        t'.grid.cells.length = t.grid.cells.length ∧
        (∀ other, other ≠ row →
          t'.grid.cells.getD other [] = t.grid.cells.getD other []) := by
  intro n
  induction n with
  | zero =>
    intro t pen col hnlen hle htsize hpen hpos hpenOk hpref hinv
    have hge : col ≥ last := by omega
    have heq : col = last := Nat.le_antisymm hle hge
    subst heq
    simp [paintCols_ge tables prev next row col pen col hge, Term.run]
    exact ⟨hinv, hpen, hpos, hpenOk, hpref, htsize⟩
  | succ n ih =>
    intro t pen col hnlen hle htsize hpen hpos hpenOk hpref hinv
    by_cases hge : col ≥ last
    · have heq : col = last := Nat.le_antisymm hle hge
      subst heq
      simp [paintCols_ge tables prev next row col pen col hge, Term.run]
      exact ⟨hinv, hpen, hpos, hpenOk, hpref, htsize⟩
    · have hlt : col < last := Nat.lt_of_not_ge hge
      have hcols : last ≤ next.size.cols := by
        rw [hlast]
        exact rowLast_le prev next row
      have hcol : col < next.size.cols := Nat.lt_of_lt_of_le hlt hcols
      by_cases hskip : rowSkip prev next row col = true
      · have hinv' :
            RowInv (prev.cells.getD row []) (next.cells.getD row [])
              (t.grid.cells.getD row []) (col + 1) next.size.cols := by
          by_cases he : cellAt next row col = cellAt prev row col
          · have heq : getCell (next.cells.getD row []) col =
                getCell (prev.cells.getD row []) col := by
              simpa [cellAt_row] using he
            exact rowInv_skip_eq _ _ _ col next.size.cols hinv hcol heq
          · have htail : (cellAt next row col).kind = .tail := by
              unfold rowSkip at hskip
              simp at hskip
              cases hskip with
              | inl heq =>
                exact (he heq).elim
              | inr ht => exact ht
            have htail' : (getCell (next.cells.getD row []) col).kind = .tail := by
              simpa [cellAt_row] using htail
            exact rowInv_skip_tail _ _ _ col next.size.cols hinv hcol htail'
        have hrec :=
          ih t pen (col + 1) (by omega) (Nat.succ_le_of_lt hlt) htsize hpen hpos hpenOk
            hpref hinv'
        simpa [paintCols_skip tables prev next row last pen col hge hskip] using hrec
      · have hskip' : rowSkip prev next row col = false := by
          cases hs : rowSkip prev next row col <;> simp_all
        have herase : rowErase next row col last = false := hnoerase col hlt
        have hsf := rowSkip_false prev next row col hskip'
        have htail : (cellAt next row col).kind ≠ .tail := hsf.2
        have hpw := next_paint_ok tables next row col hn hpaint hr hcol
        have hsafe :=
          cell_safe_of_wf tables next row col hn hr hcol hpw htail
        have hne : t.grid.cells.getD row [] ≠ [] := by
          intro hempty
          have hlen0 : (t.grid.cells.getD row []).length = 0 := by
            rw [hempty]
            rfl
          have : next.size.cols = 0 := by
            rw [← hinv.lenT, hlen0]
          have : next.size.cols ≥ 1 := (wf_unpack tables next hn).2.1
          omega
        have hlen : (t.grid.cells.getD row []).length = t.grid.size.cols := by
          rw [hinv.lenT, htsize]
        let painted := rowPaint tables pen next row col
        let t1 := Term.run adv t (painted.ops.drop pen.ops.length)
        have ht1pen : t1.pen = painted.style := by
          have := rowPaint_run_pen adv t tables pen next row col hpenOk hpen hpos hn hstyles
            htsize hr hcol hpw htail
          simpa [t1, painted, rowPaint_style] using this
        have ht1pos : t1.pos = painted.pos :=
          rowPaint_run_pos adv t tables pen next row col hpenOk hpen hpos hn hstyles htsize
            hr hcol hne hlen hpw htail hsafe
        have ht1size : t1.grid.size = next.size := by
          have := rowPaint_run_size adv t tables pen next row col hpen hpos hpw htail
          simpa [t1, painted, htsize] using this
        have ht1pref : tablesPrefix tables t1.tables :=
          rowPaint_run_prefix adv t tables pen next row col hpen hpos hpw htail tables hpref
        have ht1ok : rowOk (t1.grid.cells.getD row []) = true :=
          rowPaint_run_rowOk adv t tables pen next row col hpenOk hpen hpos hn hstyles htsize
            hr hcol hne hlen hinv.ok hpw htail hsafe
        have ht1len : (t1.grid.cells.getD row []).length = next.size.cols := by
          have hkeepLen :=
            rowPaint_run_length adv t tables pen next row col row hpen hpos hpw htail
          rw [hkeepLen, hinv.lenT]
        have hcell : getCell (t1.grid.cells.getD row []) col =
            getCell (next.cells.getD row []) col := by
          have := rowPaint_run_cell adv t tables pen next row col hpref hcanon hstyles hpenOk
            hpen hpos hn htsize hr hcol hne hlen hpw htail hsafe
          simpa [t1, painted, cellAt_row] using this
        have htailW : cellWidth (getCell (next.cells.getD row []) col) = 2 →
            getCell (t1.grid.cells.getD row []) (col + 1) =
              getCell (next.cells.getD row []) (col + 1) := by
          intro hw
          have hlead : (cellAt next row col).kind = .lead := by
            have hw' : cellWidth (cellAt next row col) = 2 := by
              simpa [cellAt_row] using hw
            simp [cellWidth] at hw'
            cases hk : (cellAt next row col).kind with
            | tail => cases htail hk
            | narrow => simp [hk] at hw'
            | lead => rfl
          have := rowPaint_run_tail adv t tables pen next row col hpref hcanon hstyles hpenOk
            hpen hpos hn htsize hr hcol hne hlen hpw hlead hsafe
          simpa [t1, painted, cellAt_row] using this
        have hleft : leftCut (t.grid.cells.getD row []) col = false :=
          leftCut_false_of_inv _ _ _ col next.size.cols hinv hcol
            (by simpa [cellAt_row] using htail)
        have hkeep : ∀ i, i < next.size.cols → i ≠ col →
            ¬ (cellWidth (getCell (next.cells.getD row []) col) = 2 ∧ i = col + 1) →
            ¬ (rightCut (t.grid.cells.getD row []) col
                (cellWidth (getCell (next.cells.getD row []) col)) = true ∧
              i = col + cellWidth (getCell (next.cells.getD row []) col)) →
            getCell (t1.grid.cells.getD row []) i =
              getCell (t.grid.cells.getD row []) i := by
          intro i hi hic hwide hright
          have hi' : i < (t.grid.cells.getD row []).length := by
            rw [hinv.lenT]
            exact hi
          have hiL : ¬ (leftCut (t.grid.cells.getD row []) col = true ∧ i + 1 = col) := by
            intro hcut
            rw [hleft] at hcut
            cases hcut.1
          have := rowPaint_run_keep adv t tables pen next row col i hpenOk hpen hpos hn hstyles
            htsize hr hcol hne hlen hpw htail hsafe hi' hic
            (by simpa [cellAt_row] using hwide)
            hiL
            (by simpa [cellAt_row] using hright)
          simpa [t1, painted] using this
        have hinv1 :
            RowInv (prev.cells.getD row []) (next.cells.getD row [])
              (t1.grid.cells.getD row []) (col + 1) next.size.cols :=
          rowInv_paint _ _ _ _ col next.size.cols hinv hcol
            (by simpa [cellAt_row] using htail) ht1ok ht1len hcell htailW hkeep
        have hpen1 : styleOk t1.pen = true := by
          rw [ht1pen, rowPaint_style]
          exact styleAt_cell_ok tables next row col hn hstyles hr hcol htail
        have hrec :=
          ih t1 painted (col + 1) (by omega) (Nat.succ_le_of_lt hlt) ht1size ht1pen
            ht1pos hpen1 ht1pref hinv1
        obtain ⟨hinvL, hpenL, hposL, hokL, hprefL, hsizeL, hlenL, hotherL⟩ := hrec
        obtain ⟨mid, hmid⟩ := rowPaint_extends tables pen next row col
        obtain ⟨extra, hextra⟩ :=
          paintCols_extends tables prev next row last (last - (col + 1)) painted (col + 1) rfl
        have hops :
            (paintCols tables prev next row last pen col).ops = pen.ops ++ mid ++ extra := by
          rw [paintCols_paint tables prev next row last pen col hge hskip' herase]
          change (paintCols tables prev next row last painted (col + 1)).ops =
            pen.ops ++ mid ++ extra
          rw [hextra, hmid, List.append_assoc]
        have hrun :
            Term.run adv t
                ((paintCols tables prev next row last pen col).ops.drop pen.ops.length) =
              Term.run adv t1
                ((paintCols tables prev next row last painted (col + 1)).ops.drop
                  painted.ops.length) := by
          have hdrop :
              (paintCols tables prev next row last pen col).ops.drop pen.ops.length =
                mid ++ extra := by
            rw [hops]
            simp
          have hdrop1 :
              (paintCols tables prev next row last painted (col + 1)).ops.drop
                  painted.ops.length =
                extra := by
            rw [hextra]
            simp
          rw [hdrop, hdrop1]
          simp [t1, painted, hmid, run_append]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [hrun] using hinvL
        · have hpen' :
              (paintCols tables prev next row last pen col).style =
                (paintCols tables prev next row last painted (col + 1)).style := by
            rw [paintCols_paint tables prev next row last pen col hge hskip' herase]
          simpa [hrun, hpen'] using hpenL
        · have hpos' :
              (paintCols tables prev next row last pen col).pos =
                (paintCols tables prev next row last painted (col + 1)).pos := by
            rw [paintCols_paint tables prev next row last pen col hge hskip' herase]
          simpa [hrun, hpos'] using hposL
        · simpa [hrun] using hokL
        · simpa [hrun] using hprefL
        · simpa [hrun] using hsizeL
        · have hlen1 : t1.grid.cells.length = t.grid.cells.length :=
            rowPaint_run_cells_length adv t tables pen next row col hpen hpos hpw htail
          rw [hrun, hlenL, hlen1]
        · intro other hother
          have h1 : t1.grid.cells.getD other [] = t.grid.cells.getD other [] :=
            rowPaint_run_other_row adv t tables pen next row col other hpenOk hpen hpos hn
              hstyles htsize hr hcol hpw htail hother
          have h2 := hotherL other hother
          rw [hrun, h2, h1]

theorem row_paint_eq (adv : Adversary) (tables : Tables) (prev next : Grid)
    (t : Term) (pen : Pen) (row : Nat)
    (hp : Grid.wf tables prev = true)
    (hn : Grid.wf tables next = true)
    (hcanon : stylesCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hpaint : gridPaintOk next = true)
    (hsize : prev.size = next.size)
    (hr : row < next.size.rows)
    (hnoerase : ∀ col, col < rowLast prev next row →
      rowErase next row col (rowLast prev next row) = false)
    (htsize : t.grid.size = next.size)
    (hpen : t.pen = pen.style)
    (hpos : t.pos = pen.pos)
    (hpenOk : styleOk t.pen = true)
    (hpref : tablesPrefix tables t.tables)
    (hrow : t.grid.cells.getD row [] = prev.cells.getD row []) :
    let last := rowLast prev next row
    let pen' := paintCols tables prev next row last pen 0
    let t' := Term.run adv t (pen'.ops.drop pen.ops.length)
    (∀ j, j < next.size.cols →
        getCell (t'.grid.cells.getD row []) j = getCell (next.cells.getD row []) j) ∧
      (t'.grid.cells.getD row []).length = next.size.cols ∧
      t'.pen = pen'.style ∧
      t'.pos = pen'.pos ∧
      styleOk t'.pen = true ∧
      tablesPrefix tables t'.tables ∧
      t'.grid.size = next.size ∧
      t'.grid.cells.length = t.grid.cells.length ∧
      (∀ other, other ≠ row →
        t'.grid.cells.getD other [] = t.grid.cells.getD other []) := by
  let last := rowLast prev next row
  have hprev := row_of_wf tables prev row hp (by rw [hsize]; exact hr)
  have hnext := row_of_wf tables next row hn hr
  have hinv : RowInv (prev.cells.getD row []) (next.cells.getD row [])
      (t.grid.cells.getD row []) 0 next.size.cols := by
    rw [hrow]
    have hprevLen : (prev.cells.getD row []).length = next.size.cols := by
      rw [hprev.1, hsize]
    exact rowInv_init _ _ _ hprev.2.1 hnext.2.1 hprevLen hnext.1
  have hsound :=
    paintCols_sound adv tables prev next row last hp hn hcanon hstyles hpaint hsize hr rfl
      hnoerase (last - 0) t pen 0 rfl (Nat.zero_le _) htsize hpen hpos hpenOk hpref hinv
  obtain ⟨hinvL, hpenL, hposL, hokL, hprefL, hsizeL, hlenL, hotherL⟩ := hsound
  refine ⟨?_, hinvL.lenT, hpenL, hposL, hokL, hprefL, hsizeL, hlenL, hotherL⟩
  intro j hj
  have hagree : ∀ k, last ≤ k → k < next.size.cols →
      getCell (prev.cells.getD row []) k = getCell (next.cells.getD row []) k := by
    intro k hk hkc
    have := rowLast_agree prev next row k hk hkc
    simpa [cellAt_row] using this
  exact rowInv_finish _ _ _ last next.size.cols hinvL hagree j hj

theorem frameRows_walk_ge (tables : Tables) (prev next : Grid) (pen : Pen) (row : Nat)
    (h : row ≥ next.size.rows) :
    frameRows.walk tables prev next pen row = pen := by
  rw [frameRows.walk]
  simp [h]

theorem frameRows_walk_step (tables : Tables) (prev next : Grid) (pen : Pen) (row : Nat)
    (h : ¬ row ≥ next.size.rows) :
    frameRows.walk tables prev next pen row =
      frameRows.walk tables prev next
        (paintCols tables prev next row (rowLast prev next row) pen 0) (row + 1) := by
  rw [frameRows.walk]
  simp [h]

theorem row_eq_of_getCell (a b : Row)
    (hlen : a.length = b.length)
    (h : ∀ i, i < a.length → getCell a i = getCell b i) :
    a = b := by
  apply List.ext_getElem hlen
  intro i hi _
  have ha : getCell a i = a[i] := by
    simp [getCell, List.getD, hi]
  have hb : getCell b i = b[i] := by
    simp [getCell, List.getD, hlen ▸ hi]
  rw [← ha, ← hb]
  exact h i hi

theorem rows_eq_of_cells (g1 g2 : Grid)
    (hsize : g1.size = g2.size)
    (hlen1 : g1.cells.length = g1.size.rows)
    (hlen2 : g2.cells.length = g2.size.rows)
    (hrows : ∀ row, row < g1.size.rows →
      g1.cells.getD row [] = g2.cells.getD row []) :
    g1.cells = g2.cells := by
  apply List.ext_getElem
  · rw [hlen1, hlen2, hsize]
  · intro i hi1 hi2
    have hi : i < g1.size.rows := by
      rw [← hlen1]
      exact hi1
    have h1 := cells_getD_eq g1 i hi1
    have h2 := cells_getD_eq g2 i (by
      rw [hlen2, ← hsize, ← hlen1]
      exact hi1)
    have := hrows i hi
    rw [h1, h2] at this
    exact this

theorem frameRows_walk_extends (tables : Tables) (prev next : Grid) :
    ∀ n pen row, next.size.rows - row = n →
      ∃ extra, (frameRows.walk tables prev next pen row).ops = pen.ops ++ extra := by
  intro n
  induction n with
  | zero =>
    intro pen row h
    have hge : row ≥ next.size.rows := by omega
    rw [frameRows_walk_ge tables prev next pen row hge]
    exact ⟨[], by simp⟩
  | succ n ih =>
    intro pen row h
    by_cases hge : row ≥ next.size.rows
    · rw [frameRows_walk_ge tables prev next pen row hge]
      exact ⟨[], by simp⟩
    · rw [frameRows_walk_step tables prev next pen row hge]
      obtain ⟨mid, hmid⟩ :=
        paintCols_extends tables prev next row (rowLast prev next row)
          (rowLast prev next row - 0)
          pen 0 rfl
      obtain ⟨extra, hextra⟩ :=
        ih (paintCols tables prev next row (rowLast prev next row) pen 0) (row + 1) (by omega)
      refine ⟨mid ++ extra, ?_⟩
      rw [hextra, hmid, List.append_assoc]

theorem frameRows_sound (adv : Adversary) (tables : Tables) (prev next : Grid)
    (t : Term) (pen : Pen)
    (hp : Grid.wf tables prev = true)
    (hn : Grid.wf tables next = true)
    (hcanon : stylesCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hpaint : gridPaintOk next = true)
    (hsize : prev.size = next.size)
    (hnoerase : ∀ row col, row < next.size.rows →
      col < rowLast prev next row →
      rowErase next row col (rowLast prev next row) = false)
    (htsize : t.grid.size = next.size)
    (hpen : t.pen = pen.style)
    (hpos : t.pos = pen.pos)
    (hpenOk : styleOk t.pen = true)
    (hpref : tablesPrefix tables t.tables)
    (hgrid : t.grid.cells = prev.cells) :
    let pen' := frameRows tables pen prev next
    let t' := Term.run adv t (pen'.ops.drop pen.ops.length)
    t'.grid.cells = next.cells ∧
      t'.pen = pen'.style ∧
      t'.pos = pen'.pos ∧
      styleOk t'.pen = true ∧
      tablesPrefix tables t'.tables ∧
      t'.grid.size = next.size := by
  have hprevLen : prev.cells.length = next.size.rows := by
    have := (wf_unpack tables prev hp).2.2.2.2.1
    rw [this, hsize]
  have hnextLen : next.cells.length = next.size.rows :=
    (wf_unpack tables next hn).2.2.2.2.1
  have hwalk : ∀ n t pen row,
      next.size.rows - row = n →
      t.grid.size = next.size →
      t.grid.cells.length = next.size.rows →
      t.pen = pen.style →
      t.pos = pen.pos →
      styleOk t.pen = true →
      tablesPrefix tables t.tables →
      (∀ r, r < row → t.grid.cells.getD r [] = next.cells.getD r []) →
      (∀ r, row ≤ r → r < next.size.rows →
        t.grid.cells.getD r [] = prev.cells.getD r []) →
      let pen' := frameRows.walk tables prev next pen row
      let t' := Term.run adv t (pen'.ops.drop pen.ops.length)
      (∀ r, r < next.size.rows → t'.grid.cells.getD r [] = next.cells.getD r []) ∧
        t'.grid.cells.length = next.size.rows ∧
        t'.pen = pen'.style ∧
        t'.pos = pen'.pos ∧
        styleOk t'.pen = true ∧
        tablesPrefix tables t'.tables ∧
        t'.grid.size = next.size := by
    intro n
    induction n with
    | zero =>
      intro t pen row hnlen htsize hlen hpen hpos hpenOk hpref hdone hrest
      have hge : row ≥ next.size.rows := by omega
      simp [frameRows_walk_ge tables prev next pen row hge, Term.run]
      refine ⟨?_, hlen, hpen, hpos, hpenOk, hpref, htsize⟩
      intro r hr
      exact hdone r (Nat.lt_of_lt_of_le hr hge)
    | succ n ih =>
      intro t pen row hnlen htsize hlen hpen hpos hpenOk hpref hdone hrest
      by_cases hge : row ≥ next.size.rows
      · simp [frameRows_walk_ge tables prev next pen row hge, Term.run]
        refine ⟨?_, hlen, hpen, hpos, hpenOk, hpref, htsize⟩
        intro r hr
        exact hdone r (Nat.lt_of_lt_of_le hr hge)
      · have hr : row < next.size.rows := Nat.lt_of_not_ge hge
        have hrow : t.grid.cells.getD row [] = prev.cells.getD row [] :=
          hrest row (Nat.le_refl _) hr
        have hpainted :=
          row_paint_eq adv tables prev next t pen row hp hn hcanon hstyles hpaint hsize hr
            (fun col hcol => hnoerase row col hr hcol) htsize hpen hpos hpenOk hpref hrow
        let last := rowLast prev next row
        let painted := paintCols tables prev next row last pen 0
        let t1 := Term.run adv t (painted.ops.drop pen.ops.length)
        obtain ⟨hpoint, hlenRow, hpen1, hpos1, hok1, hpref1, hsize1, hlenCells, hother1⟩ :=
          hpainted
        have hnext := row_of_wf tables next row hn hr
        have hrow1 : t1.grid.cells.getD row [] = next.cells.getD row [] :=
          row_eq_of_getCell _ _ (by rw [hlenRow, hnext.1]) (fun i hi => hpoint i (by
            rw [hlenRow] at hi
            exact hi))
        have hlen1 : t1.grid.cells.length = next.size.rows := by
          rw [hlenCells, hlen]
        have hdone1 : ∀ r, r < row + 1 → t1.grid.cells.getD r [] = next.cells.getD r [] := by
          intro r hr1
          cases Nat.lt_succ_iff_lt_or_eq.mp hr1 with
          | inl hlt =>
            have hne : r ≠ row := Nat.ne_of_lt hlt
            rw [hother1 r hne]
            exact hdone r hlt
          | inr heq =>
            subst heq
            exact hrow1
        have hrest1 : ∀ r, row + 1 ≤ r → r < next.size.rows →
            t1.grid.cells.getD r [] = prev.cells.getD r [] := by
          intro r hle hr'
          have hne : r ≠ row := by omega
          rw [hother1 r hne]
          exact hrest r (by omega) hr'
        have hrec :=
          ih t1 painted (row + 1) (by omega) hsize1 hlen1 hpen1 hpos1 hok1 hpref1 hdone1 hrest1
        obtain ⟨hrowsL, hlenL, hpenL, hposL, hokL, hprefL, hsizeL⟩ := hrec
        obtain ⟨mid, hmid⟩ :=
          paintCols_extends tables prev next row last (last - 0) pen 0 rfl
        obtain ⟨extra, hextra⟩ :=
          frameRows_walk_extends tables prev next (next.size.rows - (row + 1)) painted (row + 1)
            rfl
        have hops :
            (frameRows.walk tables prev next pen row).ops = pen.ops ++ mid ++ extra := by
          rw [frameRows_walk_step tables prev next pen row hge]
          change (frameRows.walk tables prev next painted (row + 1)).ops = pen.ops ++ mid ++ extra
          rw [hextra, hmid, List.append_assoc]
        have hrun :
            Term.run adv t
                ((frameRows.walk tables prev next pen row).ops.drop pen.ops.length) =
              Term.run adv t1
                ((frameRows.walk tables prev next painted (row + 1)).ops.drop painted.ops.length) := by
          have hdrop :
              (frameRows.walk tables prev next pen row).ops.drop pen.ops.length = mid ++ extra := by
            rw [hops]
            simp
          have hdrop1 :
              (frameRows.walk tables prev next painted (row + 1)).ops.drop painted.ops.length =
                extra := by
            rw [hextra]
            simp
          rw [hdrop, hdrop1]
          simp [t1, painted, hmid, run_append]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [hrun] using hrowsL
        · simpa [hrun] using hlenL
        · have hpen' :
              (frameRows.walk tables prev next pen row).style =
                (frameRows.walk tables prev next painted (row + 1)).style := by
            rw [frameRows_walk_step tables prev next pen row hge]
          simpa [hrun, hpen'] using hpenL
        · have hpos' :
              (frameRows.walk tables prev next pen row).pos =
                (frameRows.walk tables prev next painted (row + 1)).pos := by
            rw [frameRows_walk_step tables prev next pen row hge]
          simpa [hrun, hpos'] using hposL
        · simpa [hrun] using hokL
        · simpa [hrun] using hprefL
        · simpa [hrun] using hsizeL
  have hlen0 : t.grid.cells.length = next.size.rows := by
    rw [hgrid, hprevLen]
  have hdone0 : ∀ r, r < 0 → t.grid.cells.getD r [] = next.cells.getD r [] := by
    intro r hr
    exact (Nat.not_lt_zero r hr).elim
  have hrest0 : ∀ r, 0 ≤ r → r < next.size.rows →
      t.grid.cells.getD r [] = prev.cells.getD r [] := by
    intro r _ hr
    have hlt : r < prev.cells.length := by
      rw [hprevLen]
      exact hr
    have h1 := cells_getD_eq t.grid r (by
      have : t.grid.cells.length = prev.cells.length := by rw [hgrid]
      rw [this]
      exact hlt)
    have h2 := cells_getD_eq prev r hlt
    rw [h1, h2]
    simp [hgrid]
  have hwalk0 :=
    hwalk (next.size.rows - 0) t pen 0 rfl htsize hlen0 hpen hpos hpenOk hpref hdone0 hrest0
  obtain ⟨hrows, hlenF, hpenF, hposF, hokF, hprefF, hsizeF⟩ := hwalk0
  have hframe : frameRows tables pen prev next = frameRows.walk tables prev next pen 0 := rfl
  let t' := Term.run adv t ((frameRows tables pen prev next).ops.drop pen.ops.length)
  have hsizeF' : t'.grid.size = next.size := by
    simpa [t', hframe] using hsizeF
  have hlenF' : t'.grid.cells.length = t'.grid.size.rows := by
    have hlenWalk := hlenF
    rw [← hframe] at hlenWalk
    rw [hlenWalk, hsizeF']
  have hrows' : ∀ row, row < t'.grid.size.rows →
      t'.grid.cells.getD row [] = next.cells.getD row [] := by
    intro row hr
    have hr' : row < next.size.rows := by
      rw [← hsizeF']
      exact hr
    have hrow := hrows row hr'
    rw [← hframe] at hrow
    exact hrow
  refine ⟨?_, ?_, ?_, ?_, ?_, hsizeF'⟩
  · exact rows_eq_of_cells t'.grid next hsizeF' hlenF' hnextLen hrows'
  · simpa [t', hframe] using hpenF
  · simpa [t', hframe] using hposF
  · simpa [t', hframe] using hokF
  · simpa [t', hframe] using hprefF

end Hemoterm
