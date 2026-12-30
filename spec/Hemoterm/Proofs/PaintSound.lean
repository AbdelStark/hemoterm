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

theorem paintText_cells_length (adv : Adversary) (t : Term) (row col : Nat) (text : String) :
    (paintText adv t row col text).grid.cells.length = t.grid.cells.length := by
  unfold paintText
  exact paintCell_cells_length _ _ _ _ _ _ _

theorem applyWrite_cells_length (adv : Adversary) (t : Term) (c : Char) :
    (applyWrite adv t c).grid.cells.length = t.grid.cells.length := by
  unfold applyWrite
  by_cases hcont : Hemoterm.Grapheme.continuesCluster t.pending c = true
  · simp [hcont]
    exact paintText_cells_length adv t t.clusterRow t.clusterCol _
  · have hfalse : Hemoterm.Grapheme.continuesCluster t.pending c = false := by
      cases h : Hemoterm.Grapheme.continuesCluster t.pending c <;> simp_all
    simp [hfalse]
    by_cases hb : t.rowOf ≥ t.grid.size.rows ∨ t.colOf adv ≥ t.grid.size.cols
    · simp [hb]
    · simp [hb]
      exact paintText_cells_length adv t t.rowOf (t.colOf adv) (String.singleton c)

theorem rowPaint_run_cells_length (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col : Nat)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail) :
    (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.length =
      t.grid.cells.length := by
  rw [rowPaint_run_scalar adv t tables pen next row col hpen hpos hpaint htail]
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

theorem rowBreakWalk_ge (tables : Tables) (row : Row) (prev : Option Cell) (i : Nat)
    (h : i ≥ row.length) :
    rowBreakWalk tables row prev i = true := by
  rw [rowBreakWalk.eq_def]
  simp [h]

theorem rowBreakWalk_tail (tables : Tables) (row : Row) (prev : Option Cell) (i : Nat)
    (hi : ¬ i ≥ row.length) (ht : (getCell row i).kind = .tail) :
    rowBreakWalk tables row prev i = rowBreakWalk tables row prev (i + 1) := by
  rw [rowBreakWalk.eq_def]
  simp [hi, ht]

theorem rowBreakWalk_none (tables : Tables) (row : Row) (i : Nat)
    (hi : ¬ i ≥ row.length) (ht : (getCell row i).kind ≠ .tail) :
    rowBreakWalk tables row none i = rowBreakWalk tables row (some (getCell row i)) (i + 1) := by
  rw [rowBreakWalk.eq_def]
  simp [hi, ht]

theorem rowBreakWalk_some (tables : Tables) (row : Row) (prev : Cell) (i : Nat)
    (hi : ¬ i ≥ row.length) (ht : (getCell row i).kind ≠ .tail) :
    rowBreakWalk tables row (some prev) i =
      (breaksFrom tables prev (getCell row i) &&
        rowBreakWalk tables row (some (getCell row i)) (i + 1)) := by
  rw [rowBreakWalk.eq_def]
  simp [hi, ht]

theorem rowBreakWalk_true_some (tables : Tables) (row : Row) (prev : Cell) (i : Nat)
    (h : rowBreakWalk tables row (some prev) i = true) (hi : i < row.length)
    (ht : (getCell row i).kind ≠ .tail) :
    breaksFrom tables prev (getCell row i) = true := by
  have hnge : ¬ i ≥ row.length := Nat.not_le_of_lt hi
  rw [rowBreakWalk_some tables row prev i hnge ht] at h
  simp [Bool.and_eq_true] at h
  exact h.1

theorem rowBreakWalk_after (tables : Tables) (row : Row) :
    ∀ n i (prev : Option Cell), row.length - i = n →
      rowBreakWalk tables row prev i = true →
        ∀ col, i ≤ col → col < row.length → (getCell row col).kind ≠ .tail →
          rowBreakWalk tables row (some (getCell row col)) (col + 1) = true := by
  intro n
  induction n with
  | zero =>
    intro i prev hn hwalk col hi hcol ht
    omega
  | succ n ih =>
    intro i prev hn hwalk col hi hcol ht
    by_cases heq : col = i
    · subst heq
      have hnge : ¬ col ≥ row.length := Nat.not_le_of_lt hcol
      cases prev with
      | none =>
        rw [rowBreakWalk_none tables row col hnge ht] at hwalk
        exact hwalk
      | some p =>
        rw [rowBreakWalk_some tables row p col hnge ht] at hwalk
        simp [Bool.and_eq_true] at hwalk
        exact hwalk.2
    · have hlt : i < col := Nat.lt_of_le_of_ne hi (Ne.symm heq)
      have hiLen : i < row.length := Nat.lt_trans hlt hcol
      have hnge : ¬ i ≥ row.length := Nat.not_le_of_lt hiLen
      by_cases ht_i : (getCell row i).kind = .tail
      · rw [rowBreakWalk_tail tables row prev i hnge ht_i] at hwalk
        exact ih (i + 1) prev (by omega) hwalk col (Nat.succ_le_of_lt hlt) hcol ht
      · cases prev with
        | none =>
          rw [rowBreakWalk_none tables row i hnge ht_i] at hwalk
          exact ih (i + 1) (some (getCell row i)) (by omega) hwalk col
            (Nat.succ_le_of_lt hlt) hcol ht
        | some p =>
          rw [rowBreakWalk_some tables row p i hnge ht_i] at hwalk
          have hrest : rowBreakWalk tables row (some (getCell row i)) (i + 1) = true := by
            simp [Bool.and_eq_true] at hwalk
            exact hwalk.2
          exact ih (i + 1) (some (getCell row i)) (by omega) hrest col
            (Nat.succ_le_of_lt hlt) hcol ht

theorem rowBreakWalk_reach (tables : Tables) (row : Row) :
    ∀ n i (prev : Option Cell), row.length - i = n →
      rowBreakWalk tables row prev i = true →
        ∀ col, i ≤ col → col < row.length → (getCell row col).kind ≠ .tail →
          (∀ k, i ≤ k → k < col → (getCell row k).kind = .tail) →
            (match prev with
              | none => True
              | some p => breaksFrom tables p (getCell row col) = true) ∧
              rowBreakWalk tables row (some (getCell row col)) (col + 1) = true := by
  intro n
  induction n with
  | zero =>
    intro i prev hn hwalk col hi hcol ht hbetween
    omega
  | succ n ih =>
    intro i prev hn hwalk col hi hcol ht hbetween
    by_cases heq : col = i
    · subst heq
      have hnge : ¬ col ≥ row.length := Nat.not_le_of_lt hcol
      cases prev with
      | none =>
        rw [rowBreakWalk_none tables row col hnge ht] at hwalk
        exact ⟨trivial, hwalk⟩
      | some p =>
        have hbreak := rowBreakWalk_true_some tables row p col hwalk hcol ht
        rw [rowBreakWalk_some tables row p col hnge ht] at hwalk
        have hrest : rowBreakWalk tables row (some (getCell row col)) (col + 1) = true := by
          simp [Bool.and_eq_true] at hwalk
          exact hwalk.2
        exact ⟨hbreak, hrest⟩
    · have hlt : i < col := Nat.lt_of_le_of_ne hi (Ne.symm heq)
      have hiLen : i < row.length := Nat.lt_trans hlt hcol
      have hnge : ¬ i ≥ row.length := Nat.not_le_of_lt hiLen
      have ht_i : (getCell row i).kind = .tail := hbetween i (Nat.le_refl _) hlt
      rw [rowBreakWalk_tail tables row prev i hnge ht_i] at hwalk
      exact ih (i + 1) prev (by omega) hwalk col (Nat.succ_le_of_lt hlt) hcol ht
        (fun k hk hkcol => hbetween k (Nat.le_of_succ_le hk) hkcol)

theorem breaksFrom_false (tables : Tables) (prev next : Cell)
    (h : breaksFrom tables prev next = true) (ht : next.kind ≠ .tail) :
    Hemoterm.Grapheme.continuesCluster (glyphChars tables prev.glyph) (cellLead tables next) =
      false := by
  unfold breaksFrom at h
  simp [ht] at h
  exact h

theorem rowBreakOk_next (tables : Tables) (row : Row) (col j : Nat)
    (h : rowBreakOk tables row = true)
    (hc : col < row.length)
    (htail : (getCell row col).kind ≠ .tail)
    (hj : col < j) (hjlen : j < row.length)
    (hbetween : ∀ k, col < k → k < j → (getCell row k).kind = .tail)
    (htailj : (getCell row j).kind ≠ .tail) :
    Hemoterm.Grapheme.continuesCluster (glyphChars tables (getCell row col).glyph)
        (cellLead tables (getCell row j)) = false := by
  have hafter :=
    rowBreakWalk_after tables row (row.length - 0) 0 none rfl h col (Nat.zero_le _) hc htail
  have hreach :=
    rowBreakWalk_reach tables row (row.length - (col + 1)) (col + 1)
      (some (getCell row col)) rfl hafter j (Nat.succ_le_of_lt hj) hjlen htailj
      (fun k hk hkj => hbetween k (Nat.succ_le_iff.mp hk) hkj)
  exact breaksFrom_false tables _ _ hreach.1 htailj

theorem pendingReady_of_pos_other (tables : Tables) (t : Term) (next : Grid) (row col : Nat)
    (h : ∀ j, t.pos ≠ .known row j) :
    pendingReady tables t next row col :=
  Or.inr fun j _ _ => Or.inl (h j)

theorem next_break_ok (tables : Tables) (next : Grid) (row : Nat)
    (hwf : Grid.wf tables next = true)
    (hpaint : gridPaintOk tables next = true)
    (hr : row < next.size.rows) :
    rowBreakOk tables (next.cells.getD row []) = true := by
  have hlen : next.cells.length = next.size.rows := (wf_unpack tables next hwf).2.2.2.2.1
  have hrow : row < next.cells.length := by omega
  have hget := cells_getD_eq next row hrow
  rw [hget]
  exact gridBreakOk_row tables next row hpaint hrow

theorem rowPaint_run_pending (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col : Nat)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hreadyPend : pendingReady tables t next row col) :
    (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).pending =
      [Char.ofNat (cellAt next row col).glyph] := by
  rw [rowPaint_run_scalar adv t tables pen next row col hpen hpos hpaint htail]
  have hready := rowPaint_ready adv t tables next row col hsize hr hc hpenOk hn hstyles htail
  dsimp at hready
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  have hcont :=
    ready_no_continue adv t row col (styleAt tables (cellAt next row col).style)
      (Char.ofNat (cellAt next row col).glyph)
      (by
        have hpend := pendingReady_hpend tables t next row col hreadyPend hc htail
        have hlead := cellLead_of_widthOk tables (cellAt next row col) hpaint htail
        simpa [hlead] using hpend)
  have hrowOf :
      (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition (Term.run adv t (motion t.pos row col)).pen
            (styleAt tables (cellAt next row col).style))).rowOf = row :=
    rowOf_known _ row col hready.1
  have hcolOf :
      (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition (Term.run adv t (motion t.pos row col)).pen
            (styleAt tables (cellAt next row col).style))).colOf adv = col :=
    colOf_known adv _ row col hready.1
  have hrT : row <
      (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition (Term.run adv t (motion t.pos row col)).pen
            (styleAt tables (cellAt next row col).style))).grid.size.rows := by
    rw [hready.2.1, hsize]
    exact hr
  have hcT : col <
      (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition (Term.run adv t (motion t.pos row col)).pen
            (styleAt tables (cellAt next row col).style))).grid.size.cols := by
    rw [hready.2.1, hsize]
    exact hc
  simp [Term.run, Term.stepOp, applyOp]
  exact applyWrite_pending_fresh adv _ _ hcont (by rw [hrowOf]; exact hrT)
    (by rw [hcolOf]; exact hcT)

theorem pendingReady_after_paint (tables : Tables) (next : Grid) (t1 : Term)
    (row col : Nat)
    (hn : Grid.wf tables next = true)
    (hpaint : gridPaintOk tables next = true)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hpos : t1.pos = cursorTrust tables next.size.cols row col (cellAt next row col))
    (hpend : t1.pending = [Char.ofNat (cellAt next row col).glyph]) :
    pendingReady tables t1 next row (col + 1) := by
  have hnext := row_of_wf tables next row hn hr
  have hbreak := next_break_ok tables next row hn hpaint hr
  have hlen : (next.cells.getD row []).length = next.size.cols := hnext.1
  have hok : rowOk (next.cells.getD row []) = true := hnext.2.1
  unfold cursorTrust at hpos
  by_cases hstay :
      col + cellWidth (cellAt next row col) ≥ next.size.cols ||
        !stableCell tables (cellAt next row col)
  · simp [hstay] at hpos
    refine pendingReady_of_pos_other tables t1 next row (col + 1) ?_
    intro j
    simp [hpos]
  · simp [hstay] at hpos
    refine Or.inr ?_
    intro j hj hjc
    by_cases hjeq : j = col + cellWidth (cellAt next row col)
    · have htailj : (cellAt next row j).kind = .tail ∨
          Hemoterm.Grapheme.continuesCluster t1.pending (cellLead tables (cellAt next row j)) =
            false := by
        have hwidth : cellWidth (cellAt next row col) = 1 ∨
            cellWidth (cellAt next row col) = 2 := by
          cases hk : (cellAt next row col).kind with
          | tail => cases htail hk
          | narrow => simp [cellWidth, hk]
          | lead => simp [cellWidth, hk]
        cases hwidth with
        | inl hw1 =>
          have hj1 : j = col + 1 := by
            rw [hjeq, hw1]
          have hcj : col < (next.cells.getD row []).length := by
            rw [hlen]
            exact hc
          have hjj : j < (next.cells.getD row []).length := by
            rw [hlen]
            exact hjc
          by_cases htj : (cellAt next row j).kind = .tail
          · exact Or.inl htj
          · have hnb :=
              rowBreakOk_next tables (next.cells.getD row []) col j hbreak hcj
                (by simpa [cellAt_row] using htail)
                (by omega) hjj
                (fun k hk hkj => by omega)
                (by simpa [cellAt_row] using htj)
            refine Or.inr ?_
            rw [hpend]
            have hpwj := next_paint_ok tables next row j hn hpaint hr hjc
            have hleadj := cellLead_of_widthOk tables (cellAt next row j) hpwj htj
            have hpwc := next_paint_ok tables next row col hn hpaint hr hc
            have hglyph : glyphChars tables (getCell (next.cells.getD row []) col).glyph =
                [Char.ofNat (cellAt next row col).glyph] := by
              have hscalar := (cellWidthOk_scalar (cellAt next row col) hpwc htail).1
              simpa [cellAt_row] using glyphChars_scalar tables (cellAt next row col) hscalar
            rw [hglyph] at hnb
            simpa [cellAt_row, hleadj] using hnb
        | inr hw2 =>
          have hj2 : j = col + 2 := by
            rw [hjeq, hw2]
          have hlead : (cellAt next row col).kind = .lead := by
            simp [cellWidth] at hw2
            cases hk : (cellAt next row col).kind with
            | tail => cases htail hk
            | narrow => simp [hk] at hw2
            | lead => rfl
          have hcj : col < (next.cells.getD row []).length := by
            rw [hlen]
            exact hc
          have hleadInfo := rowOk_lead (next.cells.getD row []) col hok hcj
            (by simpa [cellAt_row] using hlead)
          have hjj : j < (next.cells.getD row []).length := by
            rw [hlen]
            exact hjc
          by_cases htj : (cellAt next row j).kind = .tail
          · exact Or.inl htj
          · have hnb :=
              rowBreakOk_next tables (next.cells.getD row []) col j hbreak hcj
                (by simpa [cellAt_row] using htail)
                (by omega) hjj
                (fun k hk hkj => by
                  have : k = col + 1 := by omega
                  rw [this]
                  exact hleadInfo.2.1)
                (by simpa [cellAt_row] using htj)
            refine Or.inr ?_
            rw [hpend]
            have hpwj := next_paint_ok tables next row j hn hpaint hr hjc
            have hleadj := cellLead_of_widthOk tables (cellAt next row j) hpwj htj
            have hpwc := next_paint_ok tables next row col hn hpaint hr hc
            have hglyph : glyphChars tables (getCell (next.cells.getD row []) col).glyph =
                [Char.ofNat (cellAt next row col).glyph] := by
              have hscalar := (cellWidthOk_scalar (cellAt next row col) hpwc htail).1
              simpa [cellAt_row] using glyphChars_scalar tables (cellAt next row col) hscalar
            rw [hglyph] at hnb
            simpa [cellAt_row, hleadj] using hnb
      cases htailj with
      | inl ht => exact Or.inr (Or.inl ht)
      | inr hc' => exact Or.inr (Or.inr hc')
    · refine Or.inl ?_
      intro hp
      rw [hpos] at hp
      cases hp
      exact hjeq rfl

theorem paintCols_sound (adv : Adversary) (tables : Tables) (prev next : Grid)
    (row last : Nat)
    (_hp : Grid.wf tables prev = true)
    (hn : Grid.wf tables next = true)
    (hcanon : stylesCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hpaint : gridPaintOk tables next = true)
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
      pendingReady tables t next row col →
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
    intro t pen col hnlen hle htsize hpen hpos hpenOk hpref hinv _hready
    have hge : col ≥ last := by omega
    have heq : col = last := Nat.le_antisymm hle hge
    subst heq
    simp [paintCols_ge tables prev next row col pen col hge, Term.run]
    exact ⟨hinv, hpen, hpos, hpenOk, hpref, htsize⟩
  | succ n ih =>
    intro t pen col hnlen hle htsize hpen hpos hpenOk hpref hinv hready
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
        have hready' := pendingReady_skip tables t next row col hready
        have hrec :=
          ih t pen (col + 1) (by omega) (Nat.succ_le_of_lt hlt) htsize hpen hpos hpenOk
            hpref hinv' hready'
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
            hr hcol hne hlen hpw htail hsafe hready
        have ht1size : t1.grid.size = next.size := by
          have := rowPaint_run_size adv t tables pen next row col hpen hpos hpw htail
          simpa [t1, painted, htsize] using this
        have ht1pref : tablesPrefix tables t1.tables :=
          rowPaint_run_prefix adv t tables pen next row col hpen hpos hpw htail tables hpref
        have ht1ok : rowOk (t1.grid.cells.getD row []) = true :=
          rowPaint_run_rowOk adv t tables pen next row col hpenOk hpen hpos hn hstyles htsize
            hr hcol hne hlen hinv.ok hpw htail hsafe hready
        have ht1len : (t1.grid.cells.getD row []).length = next.size.cols := by
          have hkeepLen :=
            rowPaint_run_length adv t tables pen next row col row hpen hpos hpw htail
          rw [hkeepLen, hinv.lenT]
        have hcell : getCell (t1.grid.cells.getD row []) col =
            getCell (next.cells.getD row []) col := by
          have := rowPaint_run_cell adv t tables pen next row col hpref hcanon hstyles hpenOk
            hpen hpos hn htsize hr hcol hne hlen hpw htail hsafe hready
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
            hpen hpos hn htsize hr hcol hne hlen hpw hlead hsafe hready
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
            hready
          simpa [t1, painted] using this
        have hinv1 :
            RowInv (prev.cells.getD row []) (next.cells.getD row [])
              (t1.grid.cells.getD row []) (col + 1) next.size.cols :=
          rowInv_paint _ _ _ _ col next.size.cols hinv hcol
            (by simpa [cellAt_row] using htail) ht1ok ht1len hcell htailW hkeep
        have hpen1 : styleOk t1.pen = true := by
          rw [ht1pen, rowPaint_style]
          exact styleAt_cell_ok tables next row col hn hstyles hr hcol htail
        have ht1pend :
            t1.pending = [Char.ofNat (cellAt next row col).glyph] :=
          rowPaint_run_pending adv t tables pen next row col hpenOk hpen hpos hn hstyles
            htsize hr hcol hpw htail hready
        have ht1ready : pendingReady tables t1 next row (col + 1) :=
          pendingReady_after_paint tables next t1 row col hn hpaint hr hcol htail
            (by
              rw [ht1pos]
              simp [painted, rowPaint_pos_eq])
            ht1pend
        have hrec :=
          ih t1 painted (col + 1) (by omega) (Nat.succ_le_of_lt hlt) ht1size ht1pen
            ht1pos hpen1 ht1pref hinv1 ht1ready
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
              hstyles htsize hr hcol hpw htail hother hready
          have h2 := hotherL other hother
          rw [hrun, h2, h1]

theorem row_paint_eq (adv : Adversary) (tables : Tables) (prev next : Grid)
    (t : Term) (pen : Pen) (row : Nat)
    (hp : Grid.wf tables prev = true)
    (hn : Grid.wf tables next = true)
    (hcanon : stylesCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hpaint : gridPaintOk tables next = true)
    (hsize : prev.size = next.size)
    (hr : row < next.size.rows)
    (hnoerase : ∀ col, col < rowLast prev next row →
      rowErase next row col (rowLast prev next row) = false)
    (htsize : t.grid.size = next.size)
    (hpen : t.pen = pen.style)
    (hpos : t.pos = pen.pos)
    (hpenOk : styleOk t.pen = true)
    (hpref : tablesPrefix tables t.tables)
    (hrow : t.grid.cells.getD row [] = prev.cells.getD row [])
    (hready : pendingReady tables t next row 0) :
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
      hready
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

theorem pendingReady_of_cursor (tables : Tables) (t : Term) (next : Grid) (row : Nat)
    (h : t.pending = [] ∨ ∀ col, t.pos ≠ .known row col) :
    pendingReady tables t next row 0 := by
  cases h with
  | inl hempty => exact pendingReady_nil tables t next row 0 hempty
  | inr hpos => exact pendingReady_of_pos_other tables t next row 0 hpos

theorem cursorTrust_on_row (tables : Tables) (cols row col : Nat) (cell : Cell) :
    cursorTrust tables cols row col cell = .arbitrary row ∨
      ∃ c, cursorTrust tables cols row col cell = .known row c := by
  unfold cursorTrust
  by_cases h :
      col + cellWidth cell ≥ cols || !stableCell tables cell
  · simp [h]
  · simp [h]

theorem paintCols_pos (tables : Tables) (prev next : Grid) (row last : Nat) :
    ∀ n pen col, last - col = n →
      ((paintCols tables prev next row last pen col).ops = pen.ops ∧
          (paintCols tables prev next row last pen col).pos = pen.pos) ∨
        (paintCols tables prev next row last pen col).pos = .arbitrary row ∨
          ∃ c, (paintCols tables prev next row last pen col).pos = .known row c := by
  intro n
  induction n with
  | zero =>
    intro pen col hn
    have hge : col ≥ last := by omega
    exact Or.inl ⟨by rw [paintCols_ge tables prev next row last pen col hge],
      by rw [paintCols_ge tables prev next row last pen col hge]⟩
  | succ n ih =>
    intro pen col hn
    by_cases hge : col ≥ last
    · exact Or.inl ⟨by rw [paintCols_ge tables prev next row last pen col hge],
        by rw [paintCols_ge tables prev next row last pen col hge]⟩
    · by_cases hskip : rowSkip prev next row col = true
      · rw [paintCols_skip tables prev next row last pen col hge hskip]
        exact ih pen (col + 1) (by omega)
      · have hskip' : rowSkip prev next row col = false := by
          cases hs : rowSkip prev next row col <;> simp_all
        by_cases herase : rowErase next row col last = true
        · rw [paintCols_erase tables prev next row last pen col hge hskip' herase]
          refine Or.inr (Or.inr ⟨col, ?_⟩)
          simp [emitOps, setPen, moveTo]
        · have herase' : rowErase next row col last = false := by
            cases he : rowErase next row col last <;> simp_all
          rw [paintCols_paint tables prev next row last pen col hge hskip' herase']
          have hrec := ih (rowPaint tables pen next row col) (col + 1) (by omega)
          cases hrec with
          | inl hidle =>
            have hpos : (rowPaint tables pen next row col).pos =
                cursorTrust tables next.size.cols row col (cellAt next row col) :=
              rowPaint_pos_eq tables pen next row col
            cases cursorTrust_on_row tables next.size.cols row col (cellAt next row col) with
            | inl ha =>
              exact Or.inr (Or.inl (by rw [hidle.2, hpos, ha]))
            | inr hk =>
              obtain ⟨c, hc⟩ := hk
              exact Or.inr (Or.inr ⟨c, by rw [hidle.2, hpos, hc]⟩)
          | inr hrow =>
            exact Or.inr hrow

theorem frameRows_sound (adv : Adversary) (tables : Tables) (prev next : Grid)
    (t : Term) (pen : Pen)
    (hp : Grid.wf tables prev = true)
    (hn : Grid.wf tables next = true)
    (hcanon : stylesCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hpaint : gridPaintOk tables next = true)
    (hsize : prev.size = next.size)
    (hnoerase : ∀ row col, row < next.size.rows →
      col < rowLast prev next row →
      rowErase next row col (rowLast prev next row) = false)
    (htsize : t.grid.size = next.size)
    (hpen : t.pen = pen.style)
    (hpos : t.pos = pen.pos)
    (hpenOk : styleOk t.pen = true)
    (hpref : tablesPrefix tables t.tables)
    (hgrid : t.grid.cells = prev.cells)
    (hpend : t.pending = []) :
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
      (t.pending = [] ∨ ∀ r, row ≤ r → ∀ col, t.pos ≠ .known r col) →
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
      intro t pen row hnlen htsize hlen hpen hpos hpenOk hpref hdone hrest _hcur
      have hge : row ≥ next.size.rows := by omega
      simp [frameRows_walk_ge tables prev next pen row hge, Term.run]
      refine ⟨?_, hlen, hpen, hpos, hpenOk, hpref, htsize⟩
      intro r hr
      exact hdone r (Nat.lt_of_lt_of_le hr hge)
    | succ n ih =>
      intro t pen row hnlen htsize hlen hpen hpos hpenOk hpref hdone hrest hcur
      by_cases hge : row ≥ next.size.rows
      · simp [frameRows_walk_ge tables prev next pen row hge, Term.run]
        refine ⟨?_, hlen, hpen, hpos, hpenOk, hpref, htsize⟩
        intro r hr
        exact hdone r (Nat.lt_of_lt_of_le hr hge)
      · have hr : row < next.size.rows := Nat.lt_of_not_ge hge
        have hrow : t.grid.cells.getD row [] = prev.cells.getD row [] :=
          hrest row (Nat.le_refl _) hr
        have hready : pendingReady tables t next row 0 :=
          pendingReady_of_cursor tables t next row (by
            cases hcur with
            | inl hempty => exact Or.inl hempty
            | inr hpos' => exact Or.inr (hpos' row (Nat.le_refl _)))
        have hpainted :=
          row_paint_eq adv tables prev next t pen row hp hn hcanon hstyles hpaint hsize hr
            (fun col hcol => hnoerase row col hr hcol) htsize hpen hpos hpenOk hpref hrow
            hready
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
        have hcur1 : t1.pending = [] ∨ ∀ r, row + 1 ≤ r → ∀ col, t1.pos ≠ .known r col := by
          have hposPaint :=
            paintCols_pos tables prev next row last (last - 0) pen 0 rfl
          cases hposPaint with
          | inl hidle =>
            have ht1 : t1 = t := by
              have : painted.ops.drop pen.ops.length = [] := by
                rw [hidle.1]
                simp
              simp [t1, this, Term.run]
            rw [ht1]
            cases hcur with
            | inl hempty => exact Or.inl hempty
            | inr hpos' =>
              refine Or.inr ?_
              intro r hr' col
              exact hpos' r (Nat.le_of_succ_le hr') col
          | inr hrowPos =>
            refine Or.inr ?_
            intro r hr' col hp
            cases hrowPos with
            | inl ha =>
              rw [hpos1, ha] at hp
              cases hp
            | inr hk =>
              obtain ⟨c, hc⟩ := hk
              rw [hpos1, hc] at hp
              cases hp
              omega
        have hrec :=
          ih t1 painted (row + 1) (by omega) hsize1 hlen1 hpen1 hpos1 hok1 hpref1 hdone1 hrest1
            hcur1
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
      (Or.inl hpend)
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
