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





