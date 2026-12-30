import Hemoterm.Proofs.Row

namespace Hemoterm

open Hemoterm.Grid
open Hemoterm.Style
open Hemoterm.Width

theorem applyWrite_known_row (adv : Adversary) (t : Term) (row col : Nat) (c : Char)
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
    let interned := internStyle t.tables t.pen
    (applyWrite adv t c).grid.cells.getD row [] =
      (writeRow adv interned.1 (t.grid.cells.getD row []) t.step row col width glyph interned.2).2 := by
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
  simp [hnorm, internCluster_singleton]
  have hcutIf : (putWidth (String.singleton c) = 2 ∧ t.grid.size.cols ≤ col + 1) = False := by
    apply eq_false
    intro h
    exact hcut ⟨h.1, h.2⟩
  simp [hcutIf]
  have hne' :
      ({ t with tables := (internStyle t.tables t.pen).1 } : Term).grid.cells.getD row [] ≠ [] := hne
  have hfit' :
      col + putWidth (String.singleton c) ≤
        (({ t with tables := (internStyle t.tables t.pen).1 } : Term).grid.cells.getD row []).length :=
    hfit
  exact paintCell_row _ row col (putWidth (String.singleton c)) c.toNat
    (internStyle t.tables t.pen).2 adv hne' hfit'

theorem applyWrite_known_keep (adv : Adversary) (t : Term) (row col : Nat) (c : Char) (i : Nat)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hs : unsafeScalar c = false)
    (hw0 : clusterWidth (String.singleton c) ≠ 0)
    (hwide : ¬ (putWidth (String.singleton c) = 2 ∧ col + 1 ≥ t.grid.size.cols))
    (hi : i < (t.grid.cells.getD row []).length)
    (hic : i ≠ col)
    (hit : ¬ (putWidth (String.singleton c) = 2 ∧ i = col + 1))
    (hiL : ¬ (leftCut (t.grid.cells.getD row []) col = true ∧ i + 1 = col))
    (hiR : ¬ (rightCut (t.grid.cells.getD row []) col (putWidth (String.singleton c)) = true ∧
      i = col + putWidth (String.singleton c)))
    (hcont : Hemoterm.Grapheme.continuesCluster t.pending c = false) :
    getCell ((applyWrite adv t c).grid.cells.getD row []) i =
      getCell (t.grid.cells.getD row []) i := by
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
  have hrow := applyWrite_known_row adv t row col c hp hr hc hne hlen hs hw0 hwide hcont
  rw [hrow]
  exact getCell_writeRow_keep adv (internStyle t.tables t.pen).1 (t.grid.cells.getD row [])
    t.step row col (putWidth (String.singleton c)) c.toNat (internStyle t.tables t.pen).2 i
    hi hwidth hfit hic hit hiL hiR

theorem run_write_grid (adv : Adversary) (t : Term) (c : Char) :
    (Term.run adv t [.write c]).grid = (applyWrite adv t c).grid := by
  simp [run_write]

theorem run_write_tables (adv : Adversary) (t : Term) (c : Char) :
    (Term.run adv t [.write c]).tables = (applyWrite adv t c).tables := by
  simp [run_write]

theorem run_write_pos (adv : Adversary) (t : Term) (c : Char) :
    (Term.run adv t [.write c]).pos = (applyWrite adv t c).pos := by
  simp [run_write]

theorem run_write_pen' (adv : Adversary) (t : Term) (c : Char) :
    (Term.run adv t [.write c]).pen = t.pen :=
  run_write_pen adv t c

theorem damage_clusters (adv : Adversary) (tables : Tables) (row : Row) (step r c : Nat) :
    (damage adv tables row step r c).1.clusters = tables.clusters := by
  unfold damage
  split
  · exact internStyle_clusters tables (adv.junk step r c).2
  · rfl

theorem writeRow_tables_grow (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style : Nat) :
    ∃ extra, (writeRow adv tables row step r c width glyph style).1.styles =
      tables.styles ++ extra := by
  unfold writeRow
  by_cases hL : (decide (c > 0) && decide ((getCell row c).kind = .tail)) = true
  · by_cases hR :
        (decide (c + width < row.length) &&
          decide ((getCell row (c + width - 1)).kind = .lead)) = true
    · simp [hL, hR]
      obtain ⟨e1, h1⟩ := damage_tables_grow adv tables row step r (c - 1)
      obtain ⟨e2, h2⟩ := damage_tables_grow adv (damage adv tables row step r (c - 1)).1
        (damage adv tables row step r (c - 1)).2 step r (c + width)
      exact ⟨e1 ++ e2, by simp [h1, h2, List.append_assoc]⟩
    · simp [hL, hR]
      exact damage_tables_grow adv tables row step r (c - 1)
  · by_cases hR :
        (decide (c + width < row.length) &&
          decide ((getCell row (c + width - 1)).kind = .lead)) = true
    · simp [hL, hR]
      exact damage_tables_grow adv tables row step r (c + width)
    · simp [hL, hR]

theorem writeRow_clusters (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style : Nat) :
    (writeRow adv tables row step r c width glyph style).1.clusters = tables.clusters := by
  unfold writeRow
  by_cases hL : (decide (c > 0) && decide ((getCell row c).kind = .tail)) = true
  · by_cases hR :
        (decide (c + width < row.length) &&
          decide ((getCell row (c + width - 1)).kind = .lead)) = true
    · simp [hL, hR, damage_clusters]
    · simp [hL, hR, damage_clusters]
  · by_cases hR :
        (decide (c + width < row.length) &&
          decide ((getCell row (c + width - 1)).kind = .lead)) = true
    · simp [hL, hR, damage_clusters]
    · simp [hL, hR]

theorem paintCell_tables_grow (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary) :
    ∃ extra, (paintCell t row col width glyph styleIx adv).tables.styles =
      t.tables.styles ++ extra := by
  unfold paintCell
  cases t.grid.cells.getD row [] with
  | nil => simp
  | cons head rest =>
    by_cases hfit : col + width > (head :: rest).length
    · have hlt : rest.length + 1 < col + width := by omega
      simp [hlt]
    · have hlt : ¬ rest.length + 1 < col + width := by omega
      simp [hlt]
      exact writeRow_tables_grow adv t.tables (head :: rest) t.step row col width glyph styleIx

theorem paintCell_clusters (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary) :
    (paintCell t row col width glyph styleIx adv).tables.clusters = t.tables.clusters := by
  unfold paintCell
  cases t.grid.cells.getD row [] with
  | nil => rfl
  | cons head rest =>
    by_cases hfit : col + width > (head :: rest).length
    · have hlt : rest.length + 1 < col + width := by omega
      simp [hlt]
    · have hlt : ¬ rest.length + 1 < col + width := by omega
      simp [hlt]
      exact writeRow_clusters adv t.tables (head :: rest) t.step row col width glyph styleIx

theorem paintText_tables_grow (adv : Adversary) (t : Term) (row col : Nat) (text : String) :
    ∃ extra, (paintText adv t row col text).tables.styles = t.tables.styles ++ extra := by
  unfold paintText
  obtain ⟨e1, h1⟩ := internStyle_grow t.tables t.pen
  dsimp
  split
  · obtain ⟨e3, h3⟩ :=
      paintCell_tables_grow { t with tables := (internStyle t.tables t.pen).1 } row col 1 32
        (internStyle t.tables t.pen).2 adv
    refine ⟨e1 ++ e3, ?_⟩
    simp [h3, h1, List.append_assoc]
  · have hstyles :
        (internCluster (internStyle t.tables t.pen).1 (normalize text)).1.styles =
          (internStyle t.tables t.pen).1.styles :=
      internCluster_styles _ _
    obtain ⟨e3, h3⟩ :=
      paintCell_tables_grow
        { t with tables := (internCluster (internStyle t.tables t.pen).1 (normalize text)).1 }
        row col (putWidth (normalize text))
        (internCluster (internStyle t.tables t.pen).1 (normalize text)).2
        (internStyle t.tables t.pen).2 adv
    refine ⟨e1 ++ e3, ?_⟩
    simp [h3, hstyles, h1, List.append_assoc]

theorem paintText_clusters_grow (adv : Adversary) (t : Term) (row col : Nat) (text : String) :
    ∃ extra, (paintText adv t row col text).tables.clusters = t.tables.clusters ++ extra := by
  unfold paintText
  dsimp
  split
  · refine ⟨[], ?_⟩
    simp [paintCell_clusters, internStyle_clusters]
  · obtain ⟨extra, hgrow⟩ :=
      internCluster_grow (internStyle t.tables t.pen).1 (normalize text)
    refine ⟨extra, ?_⟩
    simp [paintCell_clusters, hgrow, internStyle_clusters]

theorem applyWrite_tables_grow (adv : Adversary) (t : Term) (c : Char) :
    ∃ extra, (applyWrite adv t c).tables.styles = t.tables.styles ++ extra := by
  unfold applyWrite
  by_cases hcont : Hemoterm.Grapheme.continuesCluster t.pending c = true
  · simp [hcont]
    exact paintText_tables_grow adv t t.clusterRow t.clusterCol _
  · have hfalse : Hemoterm.Grapheme.continuesCluster t.pending c = false := by
      cases h : Hemoterm.Grapheme.continuesCluster t.pending c <;> simp_all
    simp [hfalse]
    by_cases hb : t.rowOf ≥ t.grid.size.rows ∨ t.colOf adv ≥ t.grid.size.cols
    · simp [hb]
    · simp [hb]
      exact paintText_tables_grow adv t t.rowOf (t.colOf adv) (String.singleton c)

theorem paintText_clusters_scalar (adv : Adversary) (t : Term) (row col : Nat) (c : Char)
    (hs : unsafeScalar c = false)
    (hw0 : clusterWidth (String.singleton c) ≠ 0) :
    (paintText adv t row col (String.singleton c)).tables.clusters = t.tables.clusters := by
  have hnorm := normalize_scalar c hs hw0
  unfold paintText
  simp [hnorm, internCluster_singleton]
  split
  · simp [paintCell_clusters, internStyle_clusters]
  · simp [paintCell_clusters, internStyle_clusters]

theorem applyWrite_clusters (adv : Adversary) (t : Term) (c : Char)
    (hcont : Hemoterm.Grapheme.continuesCluster t.pending c = false)
    (hs : unsafeScalar c = false)
    (hw0 : clusterWidth (String.singleton c) ≠ 0) :
    (applyWrite adv t c).tables.clusters = t.tables.clusters := by
  rw [applyWrite_no_continue adv t c hcont]
  by_cases hb : t.rowOf ≥ t.grid.size.rows ∨ t.colOf adv ≥ t.grid.size.cols
  · simp [hb]
  · simp [hb]
    exact paintText_clusters_scalar adv t t.rowOf (t.colOf adv) c hs hw0

theorem applyWrite_clusters_grow (adv : Adversary) (t : Term) (c : Char) :
    ∃ extra, (applyWrite adv t c).tables.clusters = t.tables.clusters ++ extra := by
  unfold applyWrite
  by_cases hcont : Hemoterm.Grapheme.continuesCluster t.pending c = true
  · simp [hcont]
    exact paintText_clusters_grow adv t t.clusterRow t.clusterCol _
  · have hfalse : Hemoterm.Grapheme.continuesCluster t.pending c = false := by
      cases h : Hemoterm.Grapheme.continuesCluster t.pending c <;> simp_all
    simp [hfalse]
    by_cases hb : t.rowOf ≥ t.grid.size.rows ∨ t.colOf adv ≥ t.grid.size.cols
    · simp [hb]
    · simp [hb]
      exact paintText_clusters_grow adv t t.rowOf (t.colOf adv) (String.singleton c)

theorem applyWrite_prefix (adv : Adversary) (t : Term) (c : Char) :
    tablesPrefix t.tables (applyWrite adv t c).tables :=
  ⟨applyWrite_tables_grow adv t c, applyWrite_clusters_grow adv t c⟩

theorem rowPaint_ready (adv : Adversary) (t : Term) (tables : Tables) (next : Grid)
    (row col : Nat)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hpen : styleOk t.pen = true)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (htail : (cellAt next row col).kind ≠ .tail) :
    let moved := Term.run adv t (motion t.pos row col)
    let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables (cellAt next row col).style))
    ready.pos = .known row col ∧ ready.grid = t.grid ∧ ready.tables = t.tables ∧
      ready.pen = styleAt tables (cellAt next row col).style := by
  let moved := Term.run adv t (motion t.pos row col)
  let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables (cellAt next row col).style))
  have hrT : row < t.grid.size.rows := by
    rw [hsize]
    exact hr
  have hcT : col < t.grid.size.cols := by
    rw [hsize]
    exact hc
  have hmove := rowPaint_after_move adv t row col hrT hcT
  have hdst := rowPaint_style_ok tables next row col hn hstyles hr hc htail
  have hstyle := rowPaint_after_style adv moved (styleAt tables (cellAt next row col).style)
    (by rw [hmove.2.2.2]; exact hpen) hdst
  refine ⟨?_, ?_, ?_, hstyle.1⟩
  · rw [hstyle.2.2.2, hmove.1]
  · rw [hstyle.2.1, hmove.2.1]
  · rw [hstyle.2.2.1, hmove.2.2.1]

theorem rowPaint_run_cell (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen) (next : Grid)
    (row col : Nat)
    (htables : tablesPrefix tables t.tables)
    (hcanon : stylesCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hsafe : unsafeScalar (Char.ofNat (cellAt next row col).glyph) = false)
    (hready : pendingReady tables t next row col) :
    getCell
        ((Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.getD
          row [])
        col =
      cellAt next row col := by
  rw [rowPaint_run_scalar adv t tables pen next row col hpen hpos hpaint htail]
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  have hcell := rowPaint_cell_eq adv t tables next row col htables hcanon hstyles hpenOk hn hsize
    hr hc hne hlen hpaint htail hsafe hready
  simpa [run_write_grid] using hcell

theorem rowPaint_run_tail (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen) (next : Grid)
    (row col : Nat)
    (htables : tablesPrefix tables t.tables)
    (hcanon : stylesCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (hlead : (cellAt next row col).kind = .lead)
    (hsafe : unsafeScalar (Char.ofNat (cellAt next row col).glyph) = false)
    (hready : pendingReady tables t next row col) :
    getCell
        ((Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.getD
          row [])
        (col + 1) =
      cellAt next row (col + 1) := by
  have htail : (cellAt next row col).kind ≠ .tail := by
    simp [hlead]
  rw [rowPaint_run_scalar adv t tables pen next row col hpen hpos hpaint htail]
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  have hcell := rowPaint_tail_eq adv t tables next row col htables hcanon hstyles hpenOk hn hsize
    hr hc hne hlen hpaint hlead hsafe hready
  simpa [run_write_grid] using hcell

theorem rowPaint_run_pen (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen) (next : Grid)
    (row col : Nat)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail) :
    (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).pen =
      styleAt tables (cellAt next row col).style := by
  rw [rowPaint_run_scalar adv t tables pen next row col hpen hpos hpaint htail]
  have hready := rowPaint_ready adv t tables next row col hsize hr hc hpenOk hn hstyles htail
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  simp [run_write_pen']
  exact hready.2.2.2

theorem rowPaint_run_other_row (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col other : Nat)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hother : other ≠ row)
    (hreadyPend : pendingReady tables t next row col) :
    (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.getD
        other [] =
      t.grid.cells.getD other [] := by
  rw [rowPaint_run_scalar adv t tables pen next row col hpen hpos hpaint htail]
  have hready := rowPaint_ready adv t tables next row col hsize hr hc hpenOk hn hstyles htail
  dsimp at hready
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  have hrowOf :
      (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition (Term.run adv t (motion t.pos row col)).pen
            (styleAt tables (cellAt next row col).style))).rowOf = row :=
    rowOf_known _ row col hready.1
  have hcont :=
    ready_no_continue adv t row col (styleAt tables (cellAt next row col).style)
      (Char.ofNat (cellAt next row col).glyph)
      (by
        have hpend := pendingReady_hpend tables t next row col hreadyPend hc htail
        have hlead := cellLead_of_widthOk tables (cellAt next row col) hpaint htail
        simpa [hlead] using hpend)
  simp [run_write_grid]
  change
      (applyWrite adv
          (Term.run adv (Term.run adv t (motion t.pos row col))
            (styleTransition (Term.run adv t (motion t.pos row col)).pen
              (styleAt tables (cellAt next row col).style)))
          (Char.ofNat (cellAt next row col).glyph)).grid.cells.getD other [] =
        t.grid.cells.getD other []
  rw [applyWrite_other_row adv _ _ other (by rw [hrowOf]; exact hother) hcont, hready.2.1]

theorem tablesPrefix_refl (tables : Tables) : tablesPrefix tables tables :=
  ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem tablesPrefix_trans (a b c : Tables)
    (hab : tablesPrefix a b) (hbc : tablesPrefix b c) : tablesPrefix a c := by
  obtain ⟨⟨e1, hs1⟩, ⟨c1, hc1⟩⟩ := hab
  obtain ⟨⟨e2, hs2⟩, ⟨c2, hc2⟩⟩ := hbc
  exact ⟨⟨e1 ++ e2, by simp [hs1, hs2, List.append_assoc]⟩,
    ⟨c1 ++ c2, by simp [hc1, hc2, List.append_assoc]⟩⟩

theorem internStyle_tablesPrefix (tables : Tables) (style : Style) :
    tablesPrefix tables (internStyle tables style).1 := by
  obtain ⟨extra, hs⟩ := internStyle_grow tables style
  exact ⟨⟨extra, hs⟩, ⟨[], by rw [internStyle_clusters]; simp⟩⟩

theorem applyWrite_prefix_of (adv : Adversary) (t : Term) (c : Char) (base : Tables)
    (hp : tablesPrefix base t.tables) :
    tablesPrefix base (applyWrite adv t c).tables :=
  tablesPrefix_trans base t.tables _ hp (applyWrite_prefix adv t c)

theorem run_writes_prefix (adv : Adversary) (t : Term) (chars : List Char) (base : Tables)
    (hp : tablesPrefix base t.tables) :
    tablesPrefix base (Term.run adv t (chars.map Op.write)).tables := by
  induction chars generalizing t with
  | nil => exact hp
  | cons c rest ih =>
    rw [run_map_write_cons]
    apply ih
    rw [stepOp_write_tables]
    exact applyWrite_prefix_of adv t c base hp

theorem cellWidth_eq_cellWidthOf (cell : Cell) : cellWidth cell = cellWidthOf cell :=
  rfl

theorem rowPaint_kind_ok (cell : Cell) (htail : cell.kind ≠ .tail) :
    (if cellWidth cell = 2 then Kind.lead else Kind.narrow) = cell.kind := by
  cases hk : cell.kind with
  | tail => cases htail hk
  | lead => simp [cellWidth, hk]
  | narrow => simp [cellWidth, hk]

theorem rowPaint_cluster_cell (adv : Adversary) (t : Term) (tables : Tables) (next : Grid)
    (row col : Nat)
    (htables : tablesPrefix tables t.tables)
    (hcanon : stylesCanonical tables = true)
    (hcanonC : clustersCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hpen : styleOk t.pen = true)
    (hn : Grid.wf tables next = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hready : pendingReady tables t next row col) :
    let cell := cellAt next row col
    let moved := Term.run adv t (motion t.pos row col)
    let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
    getCell
        ((Term.run adv ready ((glyphChars tables cell.glyph).map Op.write)).grid.cells.getD row [])
        col =
      cell := by
  let cell := cellAt next row col
  let moved := Term.run adv t (motion t.pos row col)
  let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
  have hok := cell_ok_at tables next row col hn hr hc
  obtain ⟨text, htext, _, _, _, hw, hnorm, hput⟩ := cellOk_glyph tables cell hok htail
  have hchars : glyphChars tables cell.glyph = text.toList :=
    glyphChars_of_text tables cell.glyph text htext
  obtain ⟨c, rest, hcons⟩ := glyphChars_cons tables cell hok htail
  have hreadyS := rowPaint_ready adv t tables next row col hsize hr hc hpen hn hstyles htail
  dsimp at hreadyS
  have hlead : cellLead tables cell = c := cellLead_cons tables cell c rest hcons
  have hstart :
      Hemoterm.Grapheme.continuesCluster ready.pending c = false := by
    have :=
      ready_no_continue adv t row col (styleAt tables cell.style) (cellLead tables cell)
        (pendingReady_hpend tables t next row col hready hc htail)
    simpa [ready, moved, hlead] using this
  have hlist : text.toList = c :: rest := by
    rw [← hchars, hcons]
  have hof : String.ofList (c :: rest) = text := by
    rw [← hlist]
    exact ofList_toList text
  have hnorm' : normalize (String.ofList (c :: rest)) = String.ofList (c :: rest) := by
    rw [hof]
    exact hnorm
  have hw' : Hemoterm.Grapheme.writesContinue (c :: rest) = true := by
    rw [← hlist]
    exact hw
  have hput' : putWidth (String.ofList (c :: rest)) = cellWidth cell := by
    rw [hof, hput, cellWidth_eq_cellWidthOf]
  have hfit : col + putWidth (String.ofList (c :: rest)) ≤ ready.grid.size.cols := by
    rw [hput', hreadyS.2.1, hsize]
    have hwidth : cellWidth cell = 1 ∨ cellWidth cell = 2 := by
      cases hk : cell.kind with
      | tail => cases htail hk
      | narrow => simp [cellWidth, hk]
      | lead => simp [cellWidth, hk]
    cases hwidth with
    | inl h1 =>
      simp [h1]
      omega
    | inr h2 =>
      have hleadK : cell.kind = .lead := by
        simp [cellWidth] at h2
        cases hk : cell.kind with
        | tail => cases htail hk
        | narrow => simp [hk] at h2
        | lead => rfl
      have := lead_fits tables next row col hn hr hc (by simpa [cell] using hleadK)
      omega
  have hrR : row < ready.grid.size.rows := by
    rw [hreadyS.2.1, hsize]
    exact hr
  have hcR : col < ready.grid.size.cols := by
    rw [hreadyS.2.1, hsize]
    exact hc
  have hneR : ready.grid.cells.getD row [] ≠ [] := by
    rw [hreadyS.2.1]
    exact hne
  have hlenR : (ready.grid.cells.getD row []).length = ready.grid.size.cols := by
    rw [hreadyS.2.1]
    exact hlen
  have hcell :=
    run_writes_cluster_cell adv ready row col c rest hreadyS.1 hrR hcR hneR hlenR hstart hw'
      hnorm' hfit
  dsimp at hcell
  have hbeforePen :
      (Term.run adv ready ((c :: rest).dropLast.map Op.write)).pen = ready.pen :=
    run_writes_pen adv ready _
  have hprefReady : tablesPrefix tables ready.tables := by
    rw [hreadyS.2.2.1]
    exact htables
  have hprefBefore :
      tablesPrefix tables (Term.run adv ready ((c :: rest).dropLast.map Op.write)).tables :=
    run_writes_prefix adv ready _ tables hprefReady
  have hintern :=
    intern_paint_style_grown tables
      (Term.run adv ready ((c :: rest).dropLast.map Op.write)).tables next row col hprefBefore
      hcanon hn hr hc htail
  have hstyle :
      (internStyle (Term.run adv ready ((c :: rest).dropLast.map Op.write)).tables
          (Term.run adv ready ((c :: rest).dropLast.map Op.write)).pen).2 =
        cell.style := by
    rw [hbeforePen, hreadyS.2.2.2, hintern]
  have hprefIntern :
      tablesPrefix tables
        (internStyle (Term.run adv ready ((c :: rest).dropLast.map Op.write)).tables
          (Term.run adv ready ((c :: rest).dropLast.map Op.write)).pen).1 :=
    tablesPrefix_trans tables _ _
      hprefBefore
      (internStyle_tablesPrefix _ _)
  have hglyph :
      (internCluster
          (internStyle (Term.run adv ready ((c :: rest).dropLast.map Op.write)).tables
            (Term.run adv ready ((c :: rest).dropLast.map Op.write)).pen).1
          (String.ofList (c :: rest))).2 =
        cell.glyph := by
    rw [hof]
    exact internCluster_recovers tables _ cell.glyph text hprefIntern hcanonC htext
  have hkind := rowPaint_kind_ok cell htail
  have hgoal :
      getCell ((Term.run adv ready ((c :: rest).map Op.write)).grid.cells.getD row []) col =
        cell := by
    rw [hcell, hglyph, hstyle, hput', hkind]
  dsimp
  rw [hcons]
  exact hgoal

theorem rowPaint_cluster_tail (adv : Adversary) (t : Term) (tables : Tables) (next : Grid)
    (row col : Nat)
    (htables : tablesPrefix tables t.tables)
    (hcanon : stylesCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hpen : styleOk t.pen = true)
    (hn : Grid.wf tables next = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hlead : (cellAt next row col).kind = .lead)
    (hready : pendingReady tables t next row col) :
    let cell := cellAt next row col
    let moved := Term.run adv t (motion t.pos row col)
    let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
    getCell
        ((Term.run adv ready ((glyphChars tables cell.glyph).map Op.write)).grid.cells.getD row [])
        (col + 1) =
      cellAt next row (col + 1) := by
  let cell := cellAt next row col
  let moved := Term.run adv t (motion t.pos row col)
  let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
  have htail : cell.kind ≠ .tail := by
    simp [cell, hlead]
  have hok := cell_ok_at tables next row col hn hr hc
  obtain ⟨text, htext, _, _, _, hw, hnorm, hput⟩ := cellOk_glyph tables cell hok htail
  have hchars : glyphChars tables cell.glyph = text.toList :=
    glyphChars_of_text tables cell.glyph text htext
  obtain ⟨c, rest, hcons⟩ := glyphChars_cons tables cell hok htail
  have hreadyS := rowPaint_ready adv t tables next row col hsize hr hc hpen hn hstyles htail
  dsimp at hreadyS
  have hleadC : cellLead tables cell = c := cellLead_cons tables cell c rest hcons
  have hstart :
      Hemoterm.Grapheme.continuesCluster ready.pending c = false := by
    have :=
      ready_no_continue adv t row col (styleAt tables cell.style) (cellLead tables cell)
        (pendingReady_hpend tables t next row col hready hc htail)
    simpa [ready, moved, hleadC] using this
  have hlist : text.toList = c :: rest := by
    rw [← hchars, hcons]
  have hof : String.ofList (c :: rest) = text := by
    rw [← hlist]
    exact ofList_toList text
  have hnorm' : normalize (String.ofList (c :: rest)) = String.ofList (c :: rest) := by
    rw [hof]
    exact hnorm
  have hw' : Hemoterm.Grapheme.writesContinue (c :: rest) = true := by
    rw [← hlist]
    exact hw
  have hput' : putWidth (String.ofList (c :: rest)) = 2 := by
    rw [hof, hput, ← cellWidth_eq_cellWidthOf]
    simp [cell, cellWidth, hlead]
  have hfit := lead_fits tables next row col hn hr hc hlead
  have hrR : row < ready.grid.size.rows := by
    rw [hreadyS.2.1, hsize]
    exact hr
  have hc1R : col + 1 < ready.grid.size.cols := by
    rw [hreadyS.2.1, hsize]
    exact hfit
  have hneR : ready.grid.cells.getD row [] ≠ [] := by
    rw [hreadyS.2.1]
    exact hne
  have hlenR : (ready.grid.cells.getD row []).length = ready.grid.size.cols := by
    rw [hreadyS.2.1]
    exact hlen
  have hcell :=
    run_writes_cluster_tail adv ready row col c rest hreadyS.1 hrR hc1R hneR hlenR hstart hw'
      hnorm' hput'
  dsimp at hcell
  have hbeforePen :
      (Term.run adv ready ((c :: rest).dropLast.map Op.write)).pen = ready.pen :=
    run_writes_pen adv ready _
  have hprefReady : tablesPrefix tables ready.tables := by
    rw [hreadyS.2.2.1]
    exact htables
  have hprefBefore :
      tablesPrefix tables (Term.run adv ready ((c :: rest).dropLast.map Op.write)).tables :=
    run_writes_prefix adv ready _ tables hprefReady
  have hintern :=
    intern_paint_style_grown tables
      (Term.run adv ready ((c :: rest).dropLast.map Op.write)).tables next row col hprefBefore
      hcanon hn hr hc htail
  have hstyle :
      (internStyle (Term.run adv ready ((c :: rest).dropLast.map Op.write)).tables
          (Term.run adv ready ((c :: rest).dropLast.map Op.write)).pen).2 =
        cell.style := by
    rw [hbeforePen, hreadyS.2.2.2, hintern]
  have hnextTail := rowOk_lead (next.cells.getD row []) col
    (rowOk_of_wf tables next row hn hr)
    (by
      have := cells_getD_wf tables next row hn hr
      rw [this]
      exact hc)
    (by simpa [cellAt] using hlead)
  have hgoal :
      getCell ((Term.run adv ready ((c :: rest).map Op.write)).grid.cells.getD row []) (col + 1) =
        { glyph := 0, style := cell.style, kind := .tail } := by
    rw [hcell, hstyle]
  have hnext :
      cellAt next row (col + 1) = { glyph := 0, style := cell.style, kind := .tail } := by
    cases hcellEq : cellAt next row (col + 1) with
    | mk glyph style kind =>
      have hget : cellAt next row (col + 1) =
          getCell (next.cells.getD row []) (col + 1) := rfl
      have hk : kind = .tail := by
        have := hnextTail.2.1
        rw [← hget, hcellEq] at this
        exact this
      have hg : glyph = 0 := by
        have := hnextTail.2.2.1
        rw [← hget, hcellEq] at this
        exact this
      have hs : style = cell.style := by
        have := hnextTail.2.2.2
        have hleadCell : getCell (next.cells.getD row []) col = cell := rfl
        rw [← hget, hcellEq, hleadCell] at this
        exact this
      simp [hk, hg, hs]
  dsimp
  rw [hcons, hgoal, hnext]

theorem rowPaint_run_cluster_cell (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col : Nat)
    (htables : tablesPrefix tables t.tables)
    (hcanon : stylesCanonical tables = true)
    (hcanonC : clustersCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hready : pendingReady tables t next row col) :
    getCell
        ((Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.getD
          row [])
        col =
      cellAt next row col := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos]
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  exact rowPaint_cluster_cell adv t tables next row col htables hcanon hcanonC hstyles hpenOk hn
    hsize hr hc hne hlen htail hready

theorem rowPaint_run_cluster_tail (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col : Nat)
    (htables : tablesPrefix tables t.tables)
    (hcanon : stylesCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hlead : (cellAt next row col).kind = .lead)
    (hready : pendingReady tables t next row col) :
    getCell
        ((Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.getD
          row [])
        (col + 1) =
      cellAt next row (col + 1) := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos]
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  exact rowPaint_cluster_tail adv t tables next row col htables hcanon hstyles hpenOk hn hsize
    hr hc hne hlen hlead hready

theorem rowPaint_run_cluster_pen (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col : Nat)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (htail : (cellAt next row col).kind ≠ .tail) :
    (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).pen =
      styleAt tables (cellAt next row col).style := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos]
  have hready := rowPaint_ready adv t tables next row col hsize hr hc hpenOk hn hstyles htail
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen, run_writes_pen]
  exact hready.2.2.2

theorem rowPaint_run_cluster_size (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col : Nat)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos) :
    (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.size =
      t.grid.size := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos]
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  have hmoveGrid : (Term.run adv t (motion t.pos row col)).grid = t.grid :=
    run_motion_grid adv t row col
  have hstyleGrid :
      (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition t.pen (styleAt tables (cellAt next row col).style))).grid =
        t.grid := by
    rw [← hmovePen, run_style_grid, hmoveGrid]
  rw [run_writes_size, hstyleGrid]

theorem rowPaint_run_cluster_length (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col other : Nat)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos) :
    ((Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.getD
        other []).length =
      (t.grid.cells.getD other []).length := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos]
  have hmoveGrid : (Term.run adv t (motion t.pos row col)).grid = t.grid :=
    run_motion_grid adv t row col
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  have hreadyGrid :
      (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition t.pen (styleAt tables (cellAt next row col).style))).grid =
        t.grid := by
    rw [← hmovePen, run_style_grid, hmoveGrid]
  rw [run_writes_row_length, hreadyGrid]

theorem rowPaint_run_cluster_cells_length (adv : Adversary) (t : Term) (tables : Tables)
    (pen : Pen) (next : Grid) (row col : Nat)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos) :
    (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.length =
      t.grid.cells.length := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos]
  have hmoveGrid : (Term.run adv t (motion t.pos row col)).grid = t.grid :=
    run_motion_grid adv t row col
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  have hreadyGrid :
      (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition t.pen (styleAt tables (cellAt next row col).style))).grid =
        t.grid := by
    rw [← hmovePen, run_style_grid, hmoveGrid]
  rw [run_writes_cells_length, hreadyGrid]

theorem rowPaint_run_cluster_prefix (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col : Nat)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (base : Tables) (hp : tablesPrefix base t.tables) :
    tablesPrefix base
      (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).tables := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos]
  have hmoveTables : (Term.run adv t (motion t.pos row col)).tables = t.tables :=
    run_tables_motion adv t _ (motion_ops t.pos row col)
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  have hstyleTables :
      (Term.run adv (Term.run adv t (motion t.pos row col))
          (styleTransition t.pen (styleAt tables (cellAt next row col).style))).tables =
        t.tables := by
    rw [← hmovePen, run_tables_motion adv _ _ (styleTransition_ops _ _), hmoveTables]
  have hp' : tablesPrefix base
      (Term.run adv (Term.run adv t (motion t.pos row col))
        (styleTransition t.pen (styleAt tables (cellAt next row col).style))).tables := by
    rw [hstyleTables]
    exact hp
  exact run_writes_prefix adv _ _ base hp'

theorem rowPaint_run_cluster_pending (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col : Nat)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hreadyPend : pendingReady tables t next row col) :
    (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).pending =
      glyphChars tables (cellAt next row col).glyph := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos]
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  let cell := cellAt next row col
  let moved := Term.run adv t (motion t.pos row col)
  let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
  have hok := cell_ok_at tables next row col hn hr hc
  obtain ⟨text, htext, _, _, _, hw, _, _⟩ := cellOk_glyph tables cell hok htail
  have hchars : glyphChars tables cell.glyph = text.toList :=
    glyphChars_of_text tables cell.glyph text htext
  obtain ⟨c, rest, hcons⟩ := glyphChars_cons tables cell hok htail
  have hreadyS := rowPaint_ready adv t tables next row col hsize hr hc hpenOk hn hstyles htail
  dsimp at hreadyS
  have hlead : cellLead tables cell = c := cellLead_cons tables cell c rest hcons
  have hstart :
      Hemoterm.Grapheme.continuesCluster ready.pending c = false := by
    have :=
      ready_no_continue adv t row col (styleAt tables cell.style) (cellLead tables cell)
        (pendingReady_hpend tables t next row col hreadyPend hc htail)
    simpa [ready, moved, hlead] using this
  have hlist : text.toList = c :: rest := by
    rw [← hchars, hcons]
  have hw' : Hemoterm.Grapheme.writesContinue (c :: rest) = true := by
    rw [← hlist]
    exact hw
  have hrR : row < ready.grid.size.rows := by
    rw [hreadyS.2.1, hsize]
    exact hr
  have hcR : col < ready.grid.size.cols := by
    rw [hreadyS.2.1, hsize]
    exact hc
  have hstate :=
    run_writes_cluster_state adv ready row col c rest hreadyS.1 hrR hcR hstart hw'
  rw [hcons]
  exact hstate.1

theorem rowPaint_run_cluster_other_row (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col other : Nat)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hother : other ≠ row)
    (hreadyPend : pendingReady tables t next row col) :
    (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.getD
        other [] =
      t.grid.cells.getD other [] := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos]
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  let cell := cellAt next row col
  let moved := Term.run adv t (motion t.pos row col)
  let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
  have hok := cell_ok_at tables next row col hn hr hc
  obtain ⟨text, htext, _, _, _, hw, _, _⟩ := cellOk_glyph tables cell hok htail
  have hchars : glyphChars tables cell.glyph = text.toList :=
    glyphChars_of_text tables cell.glyph text htext
  obtain ⟨c, rest, hcons⟩ := glyphChars_cons tables cell hok htail
  have hreadyS := rowPaint_ready adv t tables next row col hsize hr hc hpenOk hn hstyles htail
  dsimp at hreadyS
  have hlead : cellLead tables cell = c := cellLead_cons tables cell c rest hcons
  have hstart :
      Hemoterm.Grapheme.continuesCluster ready.pending c = false := by
    have :=
      ready_no_continue adv t row col (styleAt tables cell.style) (cellLead tables cell)
        (pendingReady_hpend tables t next row col hreadyPend hc htail)
    simpa [ready, moved, hlead] using this
  have hlist : text.toList = c :: rest := by
    rw [← hchars, hcons]
  have hw' : Hemoterm.Grapheme.writesContinue (c :: rest) = true := by
    rw [← hlist]
    exact hw
  have hrR : row < ready.grid.size.rows := by
    rw [hreadyS.2.1, hsize]
    exact hr
  have hcR : col < ready.grid.size.cols := by
    rw [hreadyS.2.1, hsize]
    exact hc
  have hgrid :=
    run_writes_cluster_other_row adv ready row col c rest other hreadyS.1 hrR hcR hstart hw'
      hother
  rw [hcons, hgrid, hreadyS.2.1]

theorem prefix_fit (c : Char) (xs ys : List Char) (col cols : Nat)
    (hp : xs.IsPrefix ys)
    (hfit : col + putWidth (String.ofList (c :: ys)) ≤ cols) :
    col + putWidth (String.ofList (c :: xs)) ≤ cols := by
  have := putWidth_prefix_le c xs ys hp
  omega

theorem snoc_prefix_append (xs rest : List Char) (d : Char) (ds : List Char)
    (h : rest = d :: ds) :
    (xs ++ [d]).IsPrefix (xs ++ rest) := by
  subst h
  simp

theorem append_snoc_assoc (c : Char) (xs : List Char) (d : Char) (ds : List Char) :
    (c :: xs) ++ (d :: ds) = (c :: (xs ++ [d])) ++ ds := by
  simp [List.append_assoc]

theorem run_writes_continue_rowOk (adv : Adversary) (t : Term) (row col : Nat)
    (c : Char) (xs rest : List Char)
    (hpend : t.pending = c :: xs)
    (hrow : t.clusterRow = row)
    (hcol : t.clusterCol = col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hok : rowOk (t.grid.cells.getD row []) = true)
    (hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk (c :: xs) rest = true)
    (hnorm : normalize (String.ofList ((c :: xs) ++ rest)) =
      String.ofList ((c :: xs) ++ rest))
    (hfit : col + putWidth (String.ofList ((c :: xs) ++ rest)) ≤ t.grid.size.cols) :
    rowOk ((Term.run adv t (rest.map Op.write)).grid.cells.getD row []) = true := by
  induction rest generalizing t xs with
  | nil =>
    simpa [Term.run] using hok
  | cons d ds ih =>
    have hw := writesContinueWalk_cons (c :: xs) d ds hwalk
    have hcont : Hemoterm.Grapheme.continuesCluster t.pending d = true := by
      rw [hpend]
      exact hw.1
    let text := String.ofList (c :: (xs ++ [d]))
    have hpref : (xs ++ [d]).IsPrefix (xs ++ (d :: ds)) :=
      snoc_prefix_append xs (d :: ds) d ds rfl
    have hnorm' : normalize text = text :=
      normalize_ofList_prefix c (xs ++ [d]) (xs ++ (d :: ds)) hpref (by
        simpa [text, append_snoc_assoc] using hnorm)
    have hfit' : col + putWidth text ≤ t.grid.size.cols :=
      prefix_fit c (xs ++ [d]) (xs ++ (d :: ds)) col t.grid.size.cols hpref (by
        simpa [append_snoc_assoc] using hfit)
    have hgrid :
        (t.stepOp adv (.write d)).grid =
          (paintText adv t row col text).grid := by
      rw [stepOp_write_grid, applyWrite_continue_grid adv t d hcont, hrow, hcol, hpend]
      simp [text, String.ofList_append]
    have hok' : rowOk ((t.stepOp adv (.write d)).grid.cells.getD row []) = true := by
      rw [hgrid]
      exact paintText_rowOk adv t row col text hnorm' hok hne hlen hfit'
    have hsize : (t.stepOp adv (.write d)).grid.size = t.grid.size := by
      rw [stepOp_write_grid, applyWrite_size]
    have hr' : row < (t.stepOp adv (.write d)).grid.size.rows := by
      rw [hsize]
      exact hr
    have hc' : col < (t.stepOp adv (.write d)).grid.size.cols := by
      rw [hsize]
      exact hc
    have hlen' :
        ((t.stepOp adv (.write d)).grid.cells.getD row []).length =
          (t.stepOp adv (.write d)).grid.size.cols := by
      rw [stepOp_write_grid, applyWrite_row_length, hlen, applyWrite_size]
    have hne' : (t.stepOp adv (.write d)).grid.cells.getD row [] ≠ [] := by
      intro hempty
      have : ((t.stepOp adv (.write d)).grid.cells.getD row []).length = 0 := by
        rw [hempty]
        rfl
      rw [hlen'] at this
      omega
    have hpend' : (t.stepOp adv (.write d)).pending = c :: (xs ++ [d]) := by
      rw [stepOp_write_pending, applyWrite_continue adv t d hcont, hpend]
      simp
    have hrow' : (t.stepOp adv (.write d)).clusterRow = row := by
      rw [stepOp_write_clusterRow, applyWrite_continue adv t d hcont]
      change (paintText adv t t.clusterRow t.clusterCol _).clusterRow = row
      rw [paintText_clusterRow, hrow]
    have hcol' : (t.stepOp adv (.write d)).clusterCol = col := by
      rw [stepOp_write_clusterCol, applyWrite_continue adv t d hcont]
      change (paintText adv t t.clusterRow t.clusterCol _).clusterCol = col
      rw [paintText_clusterCol, hcol]
    have hnormD :
        normalize (String.ofList ((c :: (xs ++ [d])) ++ ds)) =
          String.ofList ((c :: (xs ++ [d])) ++ ds) := by
      simpa [append_snoc_assoc] using hnorm
    have hfitD :
        col + putWidth (String.ofList ((c :: (xs ++ [d])) ++ ds)) ≤
          (t.stepOp adv (.write d)).grid.size.cols := by
      rw [hsize]
      simpa [append_snoc_assoc] using hfit
    have ih' :=
      ih (t.stepOp adv (.write d)) (xs ++ [d]) hpend' hrow' hcol' hr' hc' hne' hlen' hok'
        hw.2 hnormD hfitD
    rw [run_map_write_cons]
    exact ih'

theorem run_writes_cluster_rowOk (adv : Adversary) (t : Term) (row col : Nat)
    (c : Char) (rest : List Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hok : rowOk (t.grid.cells.getD row []) = true)
    (hstart : Hemoterm.Grapheme.continuesCluster t.pending c = false)
    (hw : Hemoterm.Grapheme.writesContinue (c :: rest) = true)
    (hnorm : normalize (String.ofList (c :: rest)) = String.ofList (c :: rest))
    (hfit : col + putWidth (String.ofList (c :: rest)) ≤ t.grid.size.cols) :
    rowOk ((Term.run adv t ((c :: rest).map Op.write)).grid.cells.getD row []) = true := by
  have hfresh := stepOp_start_pending adv t row col c hp hr hc hstart
  have hsing : String.singleton c = String.ofList [c] :=
    String.singleton_eq_ofList.symm
  have hnorm1 : normalize (String.singleton c) = String.singleton c := by
    rw [hsing]
    exact normalize_ofList_prefix c [] rest (List.nil_prefix) (by
      simpa using hnorm)
  have hfit1 : col + putWidth (String.singleton c) ≤ t.grid.size.cols := by
    rw [hsing]
    exact prefix_fit c [] rest col t.grid.size.cols (List.nil_prefix) (by
      simpa using hfit)
  have hok1 : rowOk ((t.stepOp adv (.write c)).grid.cells.getD row []) = true := by
    rw [hfresh.2.2.2]
    exact paintText_rowOk adv t row col (String.singleton c) hnorm1 hok hne hlen hfit1
  have hsize : (t.stepOp adv (.write c)).grid.size = t.grid.size := by
    rw [stepOp_write_grid, applyWrite_size]
  have hr1 : row < (t.stepOp adv (.write c)).grid.size.rows := by
    rw [hsize]
    exact hr
  have hc1 : col < (t.stepOp adv (.write c)).grid.size.cols := by
    rw [hsize]
    exact hc
  have hlen1 :
      ((t.stepOp adv (.write c)).grid.cells.getD row []).length =
        (t.stepOp adv (.write c)).grid.size.cols := by
    rw [stepOp_write_grid, applyWrite_row_length, hlen, applyWrite_size]
  have hne1 : (t.stepOp adv (.write c)).grid.cells.getD row [] ≠ [] := by
    intro hempty
    have : ((t.stepOp adv (.write c)).grid.cells.getD row []).length = 0 := by
      rw [hempty]
      rfl
    rw [hlen1] at this
    omega
  have hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk [c] rest = true := by
    simpa [writesContinue_cons] using hw
  have hchars : (c :: ([] : List Char)) ++ rest = c :: rest := rfl
  have hnormR :
      normalize (String.ofList ((c :: ([] : List Char)) ++ rest)) =
        String.ofList ((c :: ([] : List Char)) ++ rest) := by
    rw [hchars]
    exact hnorm
  have hfitR :
      col + putWidth (String.ofList ((c :: ([] : List Char)) ++ rest)) ≤
        (t.stepOp adv (.write c)).grid.size.cols := by
    rw [hsize, hchars]
    exact hfit
  have hrest :=
    run_writes_continue_rowOk adv (t.stepOp adv (.write c)) row col c [] rest
      hfresh.1 hfresh.2.1 hfresh.2.2.1 hr1 hc1 hne1 hlen1 hok1 hwalk hnormR hfitR
  rw [run_map_write_cons]
  exact hrest

theorem clusterKeep_of_wider (row : Row) (col w w' i : Nat)
    (hw : w = 1 ∨ w = 2) (hw' : w' = 1 ∨ w' = 2)
    (hle : w ≤ w')
    (hk : clusterKeep row col w' i) :
    clusterKeep row col w i := by
  refine ⟨hk.1, ?_, hk.2.2.1, ?_⟩
  · intro h
    have : w' = 2 := by omega
    exact hk.2.1 ⟨this, h.2⟩
  · intro h
    cases hw with
    | inl h1 =>
      have hi1 : i = col + 1 := by
        rw [h1] at h
        exact h.2
      cases hw' with
      | inl h1' =>
        refine hk.2.2.2 ⟨?_, ?_⟩
        · rw [h1']
          rw [h1] at h
          exact h.1
        · rw [h1']
          exact hi1
      | inr h2' =>
        exact hk.2.1 ⟨h2', hi1⟩
    | inr h2 =>
      have hw2 : w' = 2 := by omega
      refine hk.2.2.2 ⟨?_, ?_⟩
      · rw [hw2]
        rw [h2] at h
        exact h.1
      · rw [hw2, ← h2]
        exact h.2

theorem paintText_col_kind (adv : Adversary) (t : Term) (row col : Nat) (text : String)
    (hnorm : normalize text = text)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hfit : col + putWidth text ≤ t.grid.size.cols) :
    (getCell ((paintText adv t row col text).grid.cells.getD row []) col).kind =
      if putWidth text = 2 then .lead else .narrow := by
  have hcell := paintText_cell adv t row col text hnorm hr hc hne hlen hfit
  dsimp at hcell
  rw [hcell]

theorem run_writes_continue_keep (adv : Adversary) (t : Term) (row col : Nat)
    (c : Char) (xs rest : List Char) (row0 : Row)
    (hpend : t.pending = c :: xs)
    (hrow : t.clusterRow = row)
    (hcol : t.clusterCol = col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hlen0 : row0.length = t.grid.size.cols)
    (_hok0 : rowOk row0 = true)
    (hok : rowOk (t.grid.cells.getD row []) = true)
    (hkind : (getCell (t.grid.cells.getD row []) col).kind =
      if putWidth (String.ofList (c :: xs)) = 2 then .lead else .narrow)
    (htailW : putWidth (String.ofList (c :: xs)) = 2 →
      col + 1 < row0.length ∧
        (getCell (t.grid.cells.getD row []) (col + 1)).kind = .tail)
    (hjunk : putWidth (String.ofList (c :: xs)) = 1 →
      rightCut row0 col 1 = true →
        col + 1 < (t.grid.cells.getD row []).length ∧
          (getCell (t.grid.cells.getD row []) (col + 1)).kind ≠ .lead)
    (hkeep : ∀ i, i < row0.length →
      clusterKeep row0 col (putWidth (String.ofList (c :: xs))) i →
        getCell (t.grid.cells.getD row []) i = getCell row0 i)
    (hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk (c :: xs) rest = true)
    (hnorm : normalize (String.ofList ((c :: xs) ++ rest)) =
      String.ofList ((c :: xs) ++ rest))
    (hfit : col + putWidth (String.ofList ((c :: xs) ++ rest)) ≤ t.grid.size.cols) :
    let text := String.ofList ((c :: xs) ++ rest)
    let t' := Term.run adv t (rest.map Op.write)
    rowOk (t'.grid.cells.getD row []) = true ∧
      (getCell (t'.grid.cells.getD row []) col).kind =
        (if putWidth text = 2 then .lead else .narrow) ∧
        (putWidth text = 2 →
          col + 1 < row0.length ∧
            (getCell (t'.grid.cells.getD row []) (col + 1)).kind = .tail) ∧
          (putWidth text = 1 →
            rightCut row0 col 1 = true →
              col + 1 < (t'.grid.cells.getD row []).length ∧
                (getCell (t'.grid.cells.getD row []) (col + 1)).kind ≠ .lead) ∧
            (∀ i, i < row0.length → clusterKeep row0 col (putWidth text) i →
              getCell (t'.grid.cells.getD row []) i = getCell row0 i) := by
  induction rest generalizing t xs with
  | nil =>
    dsimp
    rw [show Term.run adv t (List.map Op.write ([] : List Char)) = t from rfl,
      List.append_nil]
    exact ⟨hok, hkind, htailW, hjunk, hkeep⟩
  | cons d ds ih =>
    have hw := writesContinueWalk_cons (c :: xs) d ds hwalk
    have hcont : Hemoterm.Grapheme.continuesCluster t.pending d = true := by
      rw [hpend]
      exact hw.1
    let text := String.ofList (c :: (xs ++ [d]))
    let full := String.ofList ((c :: xs) ++ (d :: ds))
    have hpref : (xs ++ [d]).IsPrefix (xs ++ (d :: ds)) :=
      snoc_prefix_append xs (d :: ds) d ds rfl
    have hnorm' : normalize text = text :=
      normalize_ofList_prefix c (xs ++ [d]) (xs ++ (d :: ds)) hpref (by
        simpa [text, append_snoc_assoc] using hnorm)
    have hfit' : col + putWidth text ≤ t.grid.size.cols :=
      prefix_fit c (xs ++ [d]) (xs ++ (d :: ds)) col t.grid.size.cols hpref (by
        simpa [append_snoc_assoc] using hfit)
    have hgrid :
        (t.stepOp adv (.write d)).grid =
          (paintText adv t row col text).grid := by
      rw [stepOp_write_grid, applyWrite_continue_grid adv t d hcont, hrow, hcol, hpend]
      simp [text, String.ofList_append]
    have hsize : (t.stepOp adv (.write d)).grid.size = t.grid.size := by
      rw [stepOp_write_grid, applyWrite_size]
    have hlen' :
        ((t.stepOp adv (.write d)).grid.cells.getD row []).length =
          (t.stepOp adv (.write d)).grid.size.cols := by
      rw [stepOp_write_grid, applyWrite_row_length, hlen, applyWrite_size]
    have hne' : (t.stepOp adv (.write d)).grid.cells.getD row [] ≠ [] := by
      intro hempty
      have : ((t.stepOp adv (.write d)).grid.cells.getD row []).length = 0 := by
        rw [hempty]
        rfl
      rw [hlen', hsize] at this
      omega
    have hok' : rowOk ((t.stepOp adv (.write d)).grid.cells.getD row []) = true := by
      rw [hgrid]
      exact paintText_rowOk adv t row col text hnorm' hok hne hlen hfit'
    have hkind' :
        (getCell ((t.stepOp adv (.write d)).grid.cells.getD row []) col).kind =
          if putWidth text = 2 then .lead else .narrow := by
      rw [hgrid]
      exact paintText_col_kind adv t row col text hnorm' hr hc hne hlen hfit'
    have htailW' : putWidth text = 2 →
        col + 1 < row0.length ∧
          (getCell ((t.stepOp adv (.write d)).grid.cells.getD row []) (col + 1)).kind =
            .tail := by
      intro hw2
      have hfit2 : col + 2 ≤ t.grid.size.cols := by
        simpa [hw2] using hfit'
      have hc1 : col + 1 < t.grid.size.cols := by omega
      have htail := paintText_tail adv t row col text hnorm' hc1 hne hlen hw2
      refine ⟨by rw [hlen0]; exact hc1, ?_⟩
      rw [hgrid, htail]
    have hleW : putWidth (String.ofList (c :: xs)) ≤ putWidth text :=
      putWidth_prefix_le c xs (xs ++ [d]) (List.prefix_append xs [d])
    have hkeep' : ∀ i, i < row0.length → clusterKeep row0 col (putWidth text) i →
        getCell ((t.stepOp adv (.write d)).grid.cells.getD row []) i = getCell row0 i := by
      intro i hi hk
      have hiT : i < (t.grid.cells.getD row []).length := by
        rw [hlen, ← hlen0]
        exact hi
      have hprev : clusterKeep row0 col (putWidth (String.ofList (c :: xs))) i :=
        clusterKeep_of_wider row0 col _ _ i
          (putWidth_one_or_two _) (putWidth_one_or_two _) hleW hk
      have hcur : getCell (t.grid.cells.getD row []) i = getCell row0 i :=
        hkeep i hi hprev
      have hleftCur : leftCut (t.grid.cells.getD row []) col = false :=
        leftCut_of_not_tail _ _ (by
          rw [hkind]
          split <;> simp)
      have hrightCur : rightCut (t.grid.cells.getD row []) col (putWidth text) = false ∨
          i ≠ col + putWidth text := by
        by_cases hR0 : rightCut row0 col (putWidth text) = true
        · refine Or.inr ?_
          intro heq
          exact hk.2.2.2 ⟨hR0, heq⟩
        · refine Or.inl ?_
          have hR0f : rightCut row0 col (putWidth text) = false := by
            cases h : rightCut row0 col (putWidth text) <;> simp_all
          have hw12 : putWidth text = 1 ∨ putWidth text = 2 := putWidth_one_or_two text
          cases hw12 with
          | inl h1 =>
            have hwPrev : putWidth (String.ofList (c :: xs)) = 1 := by
              have := putWidth_one_or_two (String.ofList (c :: xs))
              omega
            have hnotLead : (getCell (t.grid.cells.getD row []) col).kind ≠ .lead := by
              rw [hkind, hwPrev]
              simp
            have := rightCut_of_not_lead (t.grid.cells.getD row []) col 1 hnotLead
            simpa [h1] using this
          | inr h2 =>
            have hwPrev : putWidth (String.ofList (c :: xs)) = 1 ∨
                putWidth (String.ofList (c :: xs)) = 2 :=
              putWidth_one_or_two _
            cases hwPrev with
            | inr h2p =>
              have htail := htailW h2p
              have hnotLead : (getCell (t.grid.cells.getD row []) (col + 1)).kind ≠ .lead := by
                rw [htail.2]
                simp
              have := rightCut_of_not_lead (t.grid.cells.getD row []) col 2 (by
                simpa using hnotLead)
              simpa [h2] using this
            | inl h1p =>
              by_cases hR1 : rightCut row0 col 1 = true
              · have hj := hjunk h1p hR1
                have hnotLead :
                    (getCell (t.grid.cells.getD row []) (col + 1)).kind ≠ .lead := hj.2
                have := rightCut_of_not_lead (t.grid.cells.getD row []) col 2 (by
                  simpa using hnotLead)
                simpa [h2] using this
              · have hR1f : rightCut row0 col 1 = false := by
                  cases h : rightCut row0 col 1 <;> simp_all
                have hkeep1 : clusterKeep row0 col 1 (col + 1) := by
                  refine ⟨by omega, by omega, ?_, ?_⟩
                  · intro hL
                    omega
                  · intro hR
                    exact hR1 hR.1
                have hcol1 : col + 1 < row0.length := by
                  have := (rightCut_true row0 col 2).mp
                  -- rightCut row0 2 is false; if col+2 < len then col+1 not lead
                  -- need col+1 < len from fit
                  have : col + 2 ≤ row0.length := by
                    rw [hlen0]
                    simpa [h2] using hfit'
                  omega
                have hkeepP : clusterKeep row0 col (putWidth (String.ofList (c :: xs))) (col + 1) := by
                  rw [h1p]
                  exact hkeep1
                have hsame := hkeep (col + 1) hcol1 hkeepP
                have hR0f2 : rightCut row0 col 2 = false := by
                  rw [← h2]
                  exact hR0f
                by_cases hbound : col + 2 < row0.length
                · have hnotLead0 : (getCell row0 (col + 1)).kind ≠ .lead := by
                    intro hlead
                    have hcut2 : rightCut row0 col 2 = true :=
                      (rightCut_true row0 col 2).mpr ⟨hbound, hlead⟩
                    rw [hcut2] at hR0f2
                    cases hR0f2
                  have hnotLead :
                      (getCell (t.grid.cells.getD row []) (col + 1)).kind ≠ .lead := by
                    rw [hsame]
                    exact hnotLead0
                  have := rightCut_of_not_lead (t.grid.cells.getD row []) col 2 (by
                    simpa using hnotLead)
                  simpa [h2] using this
                · have hlenCur : (t.grid.cells.getD row []).length = row0.length := by
                    rw [hlen, hlen0]
                  have : ¬ col + 2 < (t.grid.cells.getD row []).length := by
                    rw [hlenCur]
                    exact hbound
                  have hnot : ¬ col + 2 < (t.grid.cells.getD row []).length := this
                  have hRcur : rightCut (t.grid.cells.getD row []) col 2 = false := by
                    cases hR : rightCut (t.grid.cells.getD row []) col 2 with
                    | false => rfl
                    | true =>
                      exact (hnot ((rightCut_true _ _ _).mp hR).1).elim
                  simpa [h2] using hRcur
      have hiL : ¬ (leftCut (t.grid.cells.getD row []) col = true ∧ i + 1 = col) := by
        intro hL
        rw [hleftCur] at hL
        cases hL.1
      have hiR : ¬ (rightCut (t.grid.cells.getD row []) col (putWidth text) = true ∧
          i = col + putWidth text) := by
        intro hR
        cases hrightCur with
        | inl hf =>
          rw [hf] at hR
          cases hR.1
        | inr hneI => exact hneI hR.2
      have hkeepPaint :=
        paintText_keep adv t row col text i hnorm' hne hlen hfit' hiT hk.1 hk.2.1 hiL hiR
      rw [hgrid, hkeepPaint, hcur]
    have hjunk' : putWidth text = 1 →
        rightCut row0 col 1 = true →
          col + 1 < ((t.stepOp adv (.write d)).grid.cells.getD row []).length ∧
            (getCell ((t.stepOp adv (.write d)).grid.cells.getD row []) (col + 1)).kind ≠
              .lead := by
      intro h1 hR1
      have hwPrev : putWidth (String.ofList (c :: xs)) = 1 := by
        have := putWidth_one_or_two (String.ofList (c :: xs))
        omega
      have hj := hjunk hwPrev hR1
      have hnotLeadCol : (getCell (t.grid.cells.getD row []) col).kind ≠ .lead := by
        rw [hkind, hwPrev]
        simp
      have hRcur : rightCut (t.grid.cells.getD row []) col 1 = false :=
        rightCut_of_not_lead _ _ _ hnotLeadCol
      have hkeepCol1 : getCell ((paintText adv t row col text).grid.cells.getD row []) (col + 1) =
          getCell (t.grid.cells.getD row []) (col + 1) := by
        have hiT : col + 1 < (t.grid.cells.getD row []).length := hj.1
        have hleftCur : leftCut (t.grid.cells.getD row []) col = false :=
          leftCut_of_not_tail _ _ (by
            rw [hkind, hwPrev]
            simp)
        refine paintText_keep adv t row col text (col + 1) hnorm' hne hlen hfit' hiT
          (by omega) (by simp [h1]) ?_ ?_
        · intro hL
          rw [hleftCur] at hL
          cases hL.1
        · intro hR
          rw [h1] at hR
          rw [hRcur] at hR
          cases hR.1
      refine ⟨by rw [hlen', hsize, ← hlen]; exact hj.1, ?_⟩
      rw [hgrid, hkeepCol1]
      exact hj.2
    have hr' : row < (t.stepOp adv (.write d)).grid.size.rows := by
      rw [hsize]
      exact hr
    have hc' : col < (t.stepOp adv (.write d)).grid.size.cols := by
      rw [hsize]
      exact hc
    have hpend' : (t.stepOp adv (.write d)).pending = c :: (xs ++ [d]) := by
      rw [stepOp_write_pending, applyWrite_continue adv t d hcont, hpend]
      simp
    have hrow' : (t.stepOp adv (.write d)).clusterRow = row := by
      rw [stepOp_write_clusterRow, applyWrite_continue adv t d hcont]
      change (paintText adv t t.clusterRow t.clusterCol _).clusterRow = row
      rw [paintText_clusterRow, hrow]
    have hcol' : (t.stepOp adv (.write d)).clusterCol = col := by
      rw [stepOp_write_clusterCol, applyWrite_continue adv t d hcont]
      change (paintText adv t t.clusterRow t.clusterCol _).clusterCol = col
      rw [paintText_clusterCol, hcol]
    have hlen0' : row0.length = (t.stepOp adv (.write d)).grid.size.cols := by
      rw [hsize]
      exact hlen0
    have hnormD :
        normalize (String.ofList ((c :: (xs ++ [d])) ++ ds)) =
          String.ofList ((c :: (xs ++ [d])) ++ ds) := by
      simpa [append_snoc_assoc] using hnorm
    have hfitD :
        col + putWidth (String.ofList ((c :: (xs ++ [d])) ++ ds)) ≤
          (t.stepOp adv (.write d)).grid.size.cols := by
      rw [hsize]
      simpa [append_snoc_assoc] using hfit
    have hkindP :
        (getCell ((t.stepOp adv (.write d)).grid.cells.getD row []) col).kind =
          if putWidth (String.ofList (c :: (xs ++ [d]))) = 2 then .lead else .narrow :=
      hkind'
    have htailP :
        putWidth (String.ofList (c :: (xs ++ [d]))) = 2 →
          col + 1 < row0.length ∧
            (getCell ((t.stepOp adv (.write d)).grid.cells.getD row []) (col + 1)).kind =
              .tail :=
      htailW'
    have hjunkP :
        putWidth (String.ofList (c :: (xs ++ [d]))) = 1 →
          rightCut row0 col 1 = true →
            col + 1 < ((t.stepOp adv (.write d)).grid.cells.getD row []).length ∧
              (getCell ((t.stepOp adv (.write d)).grid.cells.getD row []) (col + 1)).kind ≠
                .lead :=
      hjunk'
    have hkeepP' : ∀ i, i < row0.length →
        clusterKeep row0 col (putWidth (String.ofList (c :: (xs ++ [d])))) i →
          getCell ((t.stepOp adv (.write d)).grid.cells.getD row []) i = getCell row0 i :=
      hkeep'
    have ih' :=
      ih (t.stepOp adv (.write d)) (xs ++ [d]) hpend' hrow' hcol' hr' hc' hne' hlen' hlen0'
        hok' hkindP htailP hjunkP hkeepP' hw.2 hnormD hfitD
    rw [run_map_write_cons]
    simpa [full, append_snoc_assoc] using ih'

theorem run_writes_cluster_keep (adv : Adversary) (t : Term) (row col : Nat)
    (c : Char) (rest : List Char) (i : Nat)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hok : rowOk (t.grid.cells.getD row []) = true)
    (hstart : Hemoterm.Grapheme.continuesCluster t.pending c = false)
    (hw : Hemoterm.Grapheme.writesContinue (c :: rest) = true)
    (hnorm : normalize (String.ofList (c :: rest)) = String.ofList (c :: rest))
    (hfit : col + putWidth (String.ofList (c :: rest)) ≤ t.grid.size.cols)
    (hi : i < (t.grid.cells.getD row []).length)
    (hk : clusterKeep (t.grid.cells.getD row []) col
      (putWidth (String.ofList (c :: rest))) i) :
    getCell
        ((Term.run adv t ((c :: rest).map Op.write)).grid.cells.getD row [])
        i =
      getCell (t.grid.cells.getD row []) i := by
  have hfresh := stepOp_start_pending adv t row col c hp hr hc hstart
  have hsing : String.singleton c = String.ofList [c] :=
    String.singleton_eq_ofList.symm
  have hnorm1 : normalize (String.singleton c) = String.singleton c := by
    rw [hsing]
    exact normalize_ofList_prefix c [] rest (List.nil_prefix) (by
      simpa using hnorm)
  have hfit1 : col + putWidth (String.singleton c) ≤ t.grid.size.cols := by
    rw [hsing]
    exact prefix_fit c [] rest col t.grid.size.cols (List.nil_prefix) (by
      simpa using hfit)
  have hok1 : rowOk ((t.stepOp adv (.write c)).grid.cells.getD row []) = true := by
    rw [hfresh.2.2.2]
    exact paintText_rowOk adv t row col (String.singleton c) hnorm1 hok hne hlen hfit1
  have hkind1 :
      (getCell ((t.stepOp adv (.write c)).grid.cells.getD row []) col).kind =
        if putWidth (String.ofList [c]) = 2 then .lead else .narrow := by
    rw [hfresh.2.2.2, hsing]
    exact paintText_col_kind adv t row col (String.singleton c) hnorm1 hr hc hne hlen hfit1
  have htail1 : putWidth (String.ofList [c]) = 2 →
      col + 1 < (t.grid.cells.getD row []).length ∧
        (getCell ((t.stepOp adv (.write c)).grid.cells.getD row []) (col + 1)).kind =
          .tail := by
    intro hw2
    have hfit2 : col + 2 ≤ t.grid.size.cols := by
      have hfit1' : col + putWidth (String.ofList [c]) ≤ t.grid.size.cols := by
        rw [← hsing]
        exact hfit1
      rw [hw2] at hfit1'
      exact hfit1'
    have hc1 : col + 1 < t.grid.size.cols := by omega
    have htail := paintText_tail adv t row col (String.singleton c) hnorm1 hc1 hne hlen (by
      rw [hsing]
      exact hw2)
    refine ⟨by rw [hlen]; exact hc1, ?_⟩
    rw [hfresh.2.2.2, htail]
  have hjunk1 : putWidth (String.ofList [c]) = 1 →
      rightCut (t.grid.cells.getD row []) col 1 = true →
        col + 1 < ((t.stepOp adv (.write c)).grid.cells.getD row []).length ∧
          (getCell ((t.stepOp adv (.write c)).grid.cells.getD row []) (col + 1)).kind ≠
            .lead := by
    intro h1 hR
    have hlen1 :
        ((t.stepOp adv (.write c)).grid.cells.getD row []).length =
          (t.grid.cells.getD row []).length := by
      rw [stepOp_write_grid, applyWrite_row_length]
    have hcut : rightCut (t.grid.cells.getD row []) col (putWidth (String.singleton c)) =
        true := by
      rw [hsing, h1]
      exact hR
    have hnar :=
      paintText_right_narrow adv t row col (String.singleton c) hnorm1 hne hlen hfit1 hcut
    have hi1 : col + 1 < (t.grid.cells.getD row []).length :=
      (rightCut_true _ _ _).mp hR |>.1
    refine ⟨by rw [hlen1]; exact hi1, ?_⟩
    rw [hfresh.2.2.2]
    have : col + putWidth (String.singleton c) = col + 1 := by
      rw [hsing, h1]
    rw [← this, hnar]
    simp
  have hkeep1 : ∀ j, j < (t.grid.cells.getD row []).length →
      clusterKeep (t.grid.cells.getD row []) col (putWidth (String.ofList [c])) j →
        getCell ((t.stepOp adv (.write c)).grid.cells.getD row []) j =
          getCell (t.grid.cells.getD row []) j := by
    intro j hj hkj
    rw [hfresh.2.2.2]
    have hkj' : clusterKeep (t.grid.cells.getD row []) col
        (putWidth (String.singleton c)) j := by
      rw [hsing]
      exact hkj
    exact paintText_keep adv t row col (String.singleton c) j hnorm1 hne hlen hfit1 hj
      hkj'.1 hkj'.2.1 hkj'.2.2.1 hkj'.2.2.2
  have hsize : (t.stepOp adv (.write c)).grid.size = t.grid.size := by
    rw [stepOp_write_grid, applyWrite_size]
  have hr1 : row < (t.stepOp adv (.write c)).grid.size.rows := by
    rw [hsize]
    exact hr
  have hc1 : col < (t.stepOp adv (.write c)).grid.size.cols := by
    rw [hsize]
    exact hc
  have hlen1 :
      ((t.stepOp adv (.write c)).grid.cells.getD row []).length =
        (t.stepOp adv (.write c)).grid.size.cols := by
    rw [stepOp_write_grid, applyWrite_row_length, hlen, applyWrite_size]
  have hne1 : (t.stepOp adv (.write c)).grid.cells.getD row [] ≠ [] := by
    intro hempty
    have : ((t.stepOp adv (.write c)).grid.cells.getD row []).length = 0 := by
      rw [hempty]
      rfl
    rw [hlen1] at this
    omega
  have hlen0 : (t.grid.cells.getD row []).length =
      (t.stepOp adv (.write c)).grid.size.cols := by
    rw [hsize]
    exact hlen
  have hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk [c] rest = true := by
    simpa [writesContinue_cons] using hw
  have hchars : (c :: ([] : List Char)) ++ rest = c :: rest := rfl
  have hnormR :
      normalize (String.ofList ((c :: ([] : List Char)) ++ rest)) =
        String.ofList ((c :: ([] : List Char)) ++ rest) := by
    rw [hchars]
    exact hnorm
  have hfitR :
      col + putWidth (String.ofList ((c :: ([] : List Char)) ++ rest)) ≤
        (t.stepOp adv (.write c)).grid.size.cols := by
    rw [hsize, hchars]
    exact hfit
  have hinv :=
    run_writes_continue_keep adv (t.stepOp adv (.write c)) row col c [] rest
      (t.grid.cells.getD row [])
      hfresh.1 hfresh.2.1 hfresh.2.2.1 hr1 hc1 hne1 hlen1 hlen0 hok hok1 hkind1 htail1
      hjunk1 hkeep1 hwalk hnormR hfitR
  have hi0 : i < (t.grid.cells.getD row []).length := hi
  have hk0 : clusterKeep (t.grid.cells.getD row []) col
      (putWidth (String.ofList ((c :: ([] : List Char)) ++ rest))) i := by
    rw [hchars]
    exact hk
  have := hinv.2.2.2.2 i hi0 hk0
  rw [run_map_write_cons]
  exact this

theorem rowPaint_run_cluster_keep (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col i : Nat)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hok : rowOk (t.grid.cells.getD row []) = true)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hi : i < (t.grid.cells.getD row []).length)
    (hk : clusterKeep (t.grid.cells.getD row []) col (cellWidth (cellAt next row col)) i)
    (hreadyPend : pendingReady tables t next row col) :
    getCell
        ((Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.getD
          row [])
        i =
      getCell (t.grid.cells.getD row []) i := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos]
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  let cell := cellAt next row col
  let moved := Term.run adv t (motion t.pos row col)
  let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
  have hcellOk := cell_ok_at tables next row col hn hr hc
  obtain ⟨text, htext, _, _, _, hw, hnorm, hput⟩ := cellOk_glyph tables cell hcellOk htail
  have hchars : glyphChars tables cell.glyph = text.toList :=
    glyphChars_of_text tables cell.glyph text htext
  obtain ⟨c, rest, hcons⟩ := glyphChars_cons tables cell hcellOk htail
  have hreadyS := rowPaint_ready adv t tables next row col hsize hr hc hpenOk hn hstyles htail
  dsimp at hreadyS
  have hlead : cellLead tables cell = c := cellLead_cons tables cell c rest hcons
  have hstart :
      Hemoterm.Grapheme.continuesCluster ready.pending c = false := by
    have :=
      ready_no_continue adv t row col (styleAt tables cell.style) (cellLead tables cell)
        (pendingReady_hpend tables t next row col hreadyPend hc htail)
    simpa [ready, moved, hlead] using this
  have hlist : text.toList = c :: rest := by
    rw [← hchars, hcons]
  have hof : String.ofList (c :: rest) = text := by
    rw [← hlist]
    exact ofList_toList text
  have hnorm' : normalize (String.ofList (c :: rest)) = String.ofList (c :: rest) := by
    rw [hof]
    exact hnorm
  have hw' : Hemoterm.Grapheme.writesContinue (c :: rest) = true := by
    rw [← hlist]
    exact hw
  have hput' : putWidth (String.ofList (c :: rest)) = cellWidth cell := by
    rw [hof, hput, cellWidth_eq_cellWidthOf]
  have hfit : col + putWidth (String.ofList (c :: rest)) ≤ ready.grid.size.cols := by
    rw [hput', hreadyS.2.1, hsize]
    have hwidth : cellWidth cell = 1 ∨ cellWidth cell = 2 := by
      cases hknd : cell.kind with
      | tail => cases htail hknd
      | narrow => simp [cellWidth, hknd]
      | lead => simp [cellWidth, hknd]
    cases hwidth with
    | inl h1 =>
      simp [h1]
      omega
    | inr h2 =>
      have hleadK : cell.kind = .lead := by
        simp [cellWidth] at h2
        cases hknd : cell.kind with
        | tail => cases htail hknd
        | narrow => simp [hknd] at h2
        | lead => rfl
      have := lead_fits tables next row col hn hr hc (by simpa [cell] using hleadK)
      omega
  have hrR : row < ready.grid.size.rows := by
    rw [hreadyS.2.1, hsize]
    exact hr
  have hcR : col < ready.grid.size.cols := by
    rw [hreadyS.2.1, hsize]
    exact hc
  have hneR : ready.grid.cells.getD row [] ≠ [] := by
    rw [hreadyS.2.1]
    exact hne
  have hlenR : (ready.grid.cells.getD row []).length = ready.grid.size.cols := by
    rw [hreadyS.2.1]
    exact hlen
  have hokR : rowOk (ready.grid.cells.getD row []) = true := by
    rw [hreadyS.2.1]
    exact hok
  have hiR : i < (ready.grid.cells.getD row []).length := by
    rw [hreadyS.2.1]
    exact hi
  have hkR : clusterKeep (ready.grid.cells.getD row []) col
      (putWidth (String.ofList (c :: rest))) i := by
    rw [hput', hreadyS.2.1]
    exact hk
  have hkeep :=
    run_writes_cluster_keep adv ready row col c rest i hreadyS.1 hrR hcR hneR hlenR hokR
      hstart hw' hnorm' hfit hiR hkR
  rw [hcons, hkeep, hreadyS.2.1]

theorem rowPaint_run_cluster_rowOk (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col : Nat)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hok : rowOk (t.grid.cells.getD row []) = true)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hreadyPend : pendingReady tables t next row col) :
    rowOk
        ((Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).grid.cells.getD
          row []) =
      true := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos]
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  let cell := cellAt next row col
  let moved := Term.run adv t (motion t.pos row col)
  let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
  have hcellOk := cell_ok_at tables next row col hn hr hc
  obtain ⟨text, htext, _, _, _, hw, hnorm, hput⟩ := cellOk_glyph tables cell hcellOk htail
  have hchars : glyphChars tables cell.glyph = text.toList :=
    glyphChars_of_text tables cell.glyph text htext
  obtain ⟨c, rest, hcons⟩ := glyphChars_cons tables cell hcellOk htail
  have hreadyS := rowPaint_ready adv t tables next row col hsize hr hc hpenOk hn hstyles htail
  dsimp at hreadyS
  have hlead : cellLead tables cell = c := cellLead_cons tables cell c rest hcons
  have hstart :
      Hemoterm.Grapheme.continuesCluster ready.pending c = false := by
    have :=
      ready_no_continue adv t row col (styleAt tables cell.style) (cellLead tables cell)
        (pendingReady_hpend tables t next row col hreadyPend hc htail)
    simpa [ready, moved, hlead] using this
  have hlist : text.toList = c :: rest := by
    rw [← hchars, hcons]
  have hof : String.ofList (c :: rest) = text := by
    rw [← hlist]
    exact ofList_toList text
  have hnorm' : normalize (String.ofList (c :: rest)) = String.ofList (c :: rest) := by
    rw [hof]
    exact hnorm
  have hw' : Hemoterm.Grapheme.writesContinue (c :: rest) = true := by
    rw [← hlist]
    exact hw
  have hput' : putWidth (String.ofList (c :: rest)) = cellWidth cell := by
    rw [hof, hput, cellWidth_eq_cellWidthOf]
  have hfit : col + putWidth (String.ofList (c :: rest)) ≤ ready.grid.size.cols := by
    rw [hput', hreadyS.2.1, hsize]
    have hwidth : cellWidth cell = 1 ∨ cellWidth cell = 2 := by
      cases hknd : cell.kind with
      | tail => cases htail hknd
      | narrow => simp [cellWidth, hknd]
      | lead => simp [cellWidth, hknd]
    cases hwidth with
    | inl h1 =>
      simp [h1]
      omega
    | inr h2 =>
      have hleadK : cell.kind = .lead := by
        simp [cellWidth] at h2
        cases hknd : cell.kind with
        | tail => cases htail hknd
        | narrow => simp [hknd] at h2
        | lead => rfl
      have := lead_fits tables next row col hn hr hc (by simpa [cell] using hleadK)
      omega
  have hrR : row < ready.grid.size.rows := by
    rw [hreadyS.2.1, hsize]
    exact hr
  have hcR : col < ready.grid.size.cols := by
    rw [hreadyS.2.1, hsize]
    exact hc
  have hneR : ready.grid.cells.getD row [] ≠ [] := by
    rw [hreadyS.2.1]
    exact hne
  have hlenR : (ready.grid.cells.getD row []).length = ready.grid.size.cols := by
    rw [hreadyS.2.1]
    exact hlen
  have hokR : rowOk (ready.grid.cells.getD row []) = true := by
    rw [hreadyS.2.1]
    exact hok
  have hrowOk :=
    run_writes_cluster_rowOk adv ready row col c rest hreadyS.1 hrR hcR hneR hlenR hokR
      hstart hw' hnorm' hfit
  rw [hcons]
  exact hrowOk

theorem rowPaint_run_cluster_pos (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen)
    (next : Grid) (row col : Nat)
    (hpenOk : styleOk t.pen = true)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hn : Grid.wf tables next = true)
    (hcanonC : clustersCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hsize : t.grid.size = next.size)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hreadyPend : pendingReady tables t next row col) :
    (Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length)).pos =
      (rowPaint tables pen next row col).pos := by
  rw [rowPaint_run adv t tables pen next row col hpen hpos]
  have hmovePen : (Term.run adv t (motion t.pos row col)).pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  rw [← hmovePen]
  let cell := cellAt next row col
  let moved := Term.run adv t (motion t.pos row col)
  let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
  have hcellOk := cell_ok_at tables next row col hn hr hc
  obtain ⟨text, htext, _, _, _, hw, hnorm, hput⟩ := cellOk_glyph tables cell hcellOk htail
  have hchars : glyphChars tables cell.glyph = text.toList :=
    glyphChars_of_text tables cell.glyph text htext
  obtain ⟨c, rest, hcons⟩ := glyphChars_cons tables cell hcellOk htail
  have hreadyS := rowPaint_ready adv t tables next row col hsize hr hc hpenOk hn hstyles htail
  dsimp at hreadyS
  have hlead : cellLead tables cell = c := cellLead_cons tables cell c rest hcons
  have hstart :
      Hemoterm.Grapheme.continuesCluster ready.pending c = false := by
    have :=
      ready_no_continue adv t row col (styleAt tables cell.style) (cellLead tables cell)
        (pendingReady_hpend tables t next row col hreadyPend hc htail)
    simpa [ready, moved, hlead] using this
  have hlist : text.toList = c :: rest := by
    rw [← hchars, hcons]
  have hof : String.ofList (c :: rest) = text := by
    rw [← hlist]
    exact ofList_toList text
  have hnorm' : normalize (String.ofList (c :: rest)) = String.ofList (c :: rest) := by
    rw [hof]
    exact hnorm
  have hw' : Hemoterm.Grapheme.writesContinue (c :: rest) = true := by
    rw [← hlist]
    exact hw
  have hput' : putWidth (String.ofList (c :: rest)) = cellWidth cell := by
    rw [hof, hput, cellWidth_eq_cellWidthOf]
  have hfit : col + putWidth (String.ofList (c :: rest)) ≤ ready.grid.size.cols := by
    rw [hput', hreadyS.2.1, hsize]
    have hwidth : cellWidth cell = 1 ∨ cellWidth cell = 2 := by
      cases hknd : cell.kind with
      | tail => cases htail hknd
      | narrow => simp [cellWidth, hknd]
      | lead => simp [cellWidth, hknd]
    cases hwidth with
    | inl h1 =>
      simp [h1]
      omega
    | inr h2 =>
      have hleadK : cell.kind = .lead := by
        simp [cellWidth] at h2
        cases hknd : cell.kind with
        | tail => cases htail hknd
        | narrow => simp [hknd] at h2
        | lead => rfl
      have := lead_fits tables next row col hn hr hc (by simpa [cell] using hleadK)
      omega
  have hrR : row < ready.grid.size.rows := by
    rw [hreadyS.2.1, hsize]
    exact hr
  have hcR : col < ready.grid.size.cols := by
    rw [hreadyS.2.1, hsize]
    exact hc
  have hposW :=
    run_writes_cluster_pos adv ready row col c rest hreadyS.1 hrR hcR hstart hw'
  let before := Term.run adv ready ((c :: rest).dropLast.map Op.write)
  have hsizeB : before.grid.size = ready.grid.size :=
    run_writes_size adv ready _
  have hfitB : col + putWidth (String.ofList (c :: rest)) ≤ before.grid.size.cols := by
    rw [hsizeB]
    exact hfit
  have hposT := paintText_pos adv before row col (String.ofList (c :: rest)) hnorm' hfitB
  have hstable :
      (match (String.ofList (c :: rest)).toList with
        | [ch] => stableScalar ch
        | _ => false) =
        stableCell tables cell := by
    have : (String.ofList (c :: rest)).toList = text.toList := by
      rw [hof]
    rw [this]
    exact (stableCell_of_canonical tables cell text hcanonC htext).symm
  have hcols : ready.grid.size.cols = next.size.cols := by
    rw [hreadyS.2.1, hsize]
  rw [hcons, hposW, hposT]
  have hpaintPos :
      (rowPaint tables pen next row col).pos =
        cursorTrust tables next.size.cols row col cell := by
    simp [rowPaint, cell]
  rw [hpaintPos]
  unfold afterWrite cursorTrust
  rw [hput', hsizeB, hcols]
  by_cases hbound : col + cellWidth cell ≥ next.size.cols
  · simp [hbound]
  · by_cases hst : stableCell tables cell = true
    · have hmatch : (match (c :: rest) with
          | [ch] => stableScalar ch
          | _ => false) = true := by
        have hs := hstable
        simp at hs
        rw [hs, hst]
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => simp at hmatch
      subst hrest
      have hbefore : before = ready := by
        simp [before, List.dropLast, Term.run]
      have hsc : stableScalar c = true := by
        simpa using hmatch
      simp [hbound, hst, hsc, hbefore]
      rw [hreadyS.1]
    · have hst' : stableCell tables cell = false := by
        cases hs : stableCell tables cell <;> simp_all
      have hmatch : (match (c :: rest) with
          | [ch] => stableScalar ch
          | _ => false) = false := by
        have hs := hstable
        simp at hs
        rw [hs, hst']
      simp [hbound, hst']
      intro htrue
      cases hmatch.symm.trans htrue

def lastWalk (prev next : Grid) (row cols c last : Nat) : Nat :=
  if c ≥ cols then last
  else if cellAt prev row c == cellAt next row c then lastWalk prev next row cols (c + 1) last
  else lastWalk prev next row cols (c + 1) (c + 1)
termination_by cols - c

theorem lastWalk_ge (prev next : Grid) (row cols c last : Nat) (hc : c ≥ cols) :
    lastWalk prev next row cols c last = last := by
  rw [lastWalk]
  simp [hc]

theorem lastWalk_eq_cell (prev next : Grid) (row cols c last : Nat) (hc : ¬ c ≥ cols)
    (he : (cellAt prev row c == cellAt next row c) = true) :
    lastWalk prev next row cols c last = lastWalk prev next row cols (c + 1) last := by
  rw [lastWalk]
  simp [hc, he]

theorem lastWalk_ne_cell (prev next : Grid) (row cols c last : Nat) (hc : ¬ c ≥ cols)
    (he : (cellAt prev row c == cellAt next row c) = false) :
    lastWalk prev next row cols c last = lastWalk prev next row cols (c + 1) (c + 1) := by
  rw [lastWalk]
  simp [hc, he]

theorem lastWalk_ge_last (prev next : Grid) (row cols c last : Nat)
    (hlast : last ≤ cols) (hcl : c ≥ cols ∨ last ≤ c) :
    last ≤ lastWalk prev next row cols c last := by
  induction h : cols - c generalizing c last with
  | zero =>
    have hc : c ≥ cols := by omega
    rw [lastWalk_ge prev next row cols c last hc]
    exact Nat.le_refl last
  | succ n ih =>
    by_cases hc : c ≥ cols
    · rw [lastWalk_ge prev next row cols c last hc]
      exact Nat.le_refl last
    · have hlt : c < cols := Nat.lt_of_not_ge hc
      have hlc : last ≤ c := by
        cases hcl with
        | inl hge => omega
        | inr hle => exact hle
      by_cases he : (cellAt prev row c == cellAt next row c) = true
      · rw [lastWalk_eq_cell prev next row cols c last hc he]
        exact ih (c + 1) last hlast (Or.inr (Nat.le_succ_of_le hlc)) (by omega)
      · have he' : (cellAt prev row c == cellAt next row c) = false := by
          cases hbeq : cellAt prev row c == cellAt next row c <;> simp_all
        rw [lastWalk_ne_cell prev next row cols c last hc he']
        have hge := ih (c + 1) (c + 1) (Nat.succ_le_of_lt hlt) (Or.inr (Nat.le_refl _)) (by omega)
        omega

theorem lastWalk_le (prev next : Grid) (row cols c last : Nat) (hlast : last ≤ cols) :
    lastWalk prev next row cols c last ≤ cols := by
  induction h : cols - c generalizing c last with
  | zero =>
    have hc : c ≥ cols := by omega
    rw [lastWalk_ge prev next row cols c last hc]
    exact hlast
  | succ n ih =>
    by_cases hc : c ≥ cols
    · rw [lastWalk_ge prev next row cols c last hc]
      exact hlast
    · have hlt : c < cols := Nat.lt_of_not_ge hc
      by_cases he : (cellAt prev row c == cellAt next row c) = true
      · rw [lastWalk_eq_cell prev next row cols c last hc he]
        exact ih (c + 1) last hlast (by omega)
      · have he' : (cellAt prev row c == cellAt next row c) = false := by
          cases hbeq : cellAt prev row c == cellAt next row c <;> simp_all
        rw [lastWalk_ne_cell prev next row cols c last hc he']
        exact ih (c + 1) (c + 1) (Nat.succ_le_of_lt hlt) (by omega)

theorem lastWalk_eq (prev next : Grid) (row cols j : Nat) :
    ∀ n c last, cols - c = n →
      lastWalk prev next row cols c last ≤ j → j < cols → c ≤ j →
      cellAt prev row j = cellAt next row j := by
  intro n
  induction n with
  | zero =>
    intro c last h hj hjc hcj
    have : cols ≤ c := by omega
    omega
  | succ n ih =>
    intro c last h hj hjc hcj
    by_cases hc : c ≥ cols
    · omega
    · have hlt : c < cols := Nat.lt_of_not_ge hc
      by_cases he : (cellAt prev row c == cellAt next row c) = true
      · rw [lastWalk_eq_cell prev next row cols c last hc he] at hj
        by_cases hjc' : j = c
        · rw [hjc']
          exact beq_eq he
        · have hcj' : c + 1 ≤ j := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hcj (Ne.symm hjc'))
          exact ih (c + 1) last (by omega) hj hjc hcj'
      · have he' : (cellAt prev row c == cellAt next row c) = false := by
          cases hbeq : cellAt prev row c == cellAt next row c <;> simp_all
        rw [lastWalk_ne_cell prev next row cols c last hc he'] at hj
        have hne : j ≠ c := by
          intro eq
          have hge := lastWalk_ge_last prev next row cols (c + 1) (c + 1)
            (Nat.succ_le_of_lt hlt) (Or.inr (Nat.le_refl _))
          rw [eq] at hj
          omega
        have hcj' : c + 1 ≤ j := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hcj (Ne.symm hne))
        exact ih (c + 1) (c + 1) (by omega) hj hjc hcj'

theorem lastWalk_eq' (prev next : Grid) (row cols c last j : Nat)
    (hj : lastWalk prev next row cols c last ≤ j) (hjc : j < cols) (hcj : c ≤ j) :
    cellAt prev row j = cellAt next row j :=
  lastWalk_eq prev next row cols j (cols - c) c last rfl hj hjc hcj

theorem rowLast_walk_ge (prev next : Grid) (row cols c last : Nat) (hc : c ≥ cols) :
    rowLast.walk prev next row cols c last = last := by
  rw [rowLast.walk]
  simp [hc]

theorem rowLast_walk_eq_cell (prev next : Grid) (row cols c last : Nat) (hc : ¬ c ≥ cols)
    (he : (cellAt prev row c == cellAt next row c) = true) :
    rowLast.walk prev next row cols c last = rowLast.walk prev next row cols (c + 1) last := by
  rw [rowLast.walk]
  simp [hc, he]

theorem rowLast_walk_ne_cell (prev next : Grid) (row cols c last : Nat) (hc : ¬ c ≥ cols)
    (he : (cellAt prev row c == cellAt next row c) = false) :
    rowLast.walk prev next row cols c last = rowLast.walk prev next row cols (c + 1) (c + 1) := by
  rw [rowLast.walk]
  simp [hc, he]

theorem rowLast_walk_eq (prev next : Grid) (row cols : Nat) :
    ∀ n c last, cols - c = n →
      rowLast.walk prev next row cols c last = lastWalk prev next row cols c last := by
  intro n
  induction n with
  | zero =>
    intro c last h
    have hc : c ≥ cols := by omega
    rw [rowLast_walk_ge prev next row cols c last hc, lastWalk_ge prev next row cols c last hc]
  | succ n ih =>
    intro c last h
    by_cases hc : c ≥ cols
    · rw [rowLast_walk_ge prev next row cols c last hc, lastWalk_ge prev next row cols c last hc]
    · by_cases he : (cellAt prev row c == cellAt next row c) = true
      · rw [rowLast_walk_eq_cell prev next row cols c last hc he,
          lastWalk_eq_cell prev next row cols c last hc he]
        exact ih (c + 1) last (by omega)
      · have he' : (cellAt prev row c == cellAt next row c) = false := by
          cases hbeq : cellAt prev row c == cellAt next row c <;> simp_all
        rw [rowLast_walk_ne_cell prev next row cols c last hc he',
          lastWalk_ne_cell prev next row cols c last hc he']
        exact ih (c + 1) (c + 1) (by omega)

theorem rowLast_eq_walk (prev next : Grid) (row : Nat) :
    rowLast prev next row = lastWalk prev next row next.size.cols 0 0 := by
  simp [rowLast, rowLast_walk_eq prev next row next.size.cols (next.size.cols - 0) 0 0 rfl]

end Hemoterm





