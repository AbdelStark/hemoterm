import Hemoterm.Proofs.PaintSound

namespace Hemoterm

open Hemoterm.Grid
open Hemoterm.Style
open Hemoterm.Width

theorem tablesPrefix_self (tables : Tables) : tablesPrefix tables tables :=
  ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem Shows_size (t : Term) (grid : Grid) (cursor : Cursor)
    (h : t.Shows grid cursor = true) :
    t.grid.size = grid.size := by
  simp [Term.Shows, Bool.and_eq_true] at h
  exact h.1.1.1.1

theorem Shows_cells (t : Term) (grid : Grid) (cursor : Cursor)
    (h : t.Shows grid cursor = true) :
    t.grid.cells = grid.cells := by
  simp [Term.Shows, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem Shows_pen (t : Term) (grid : Grid) (cursor : Cursor)
    (h : t.Shows grid cursor = true) :
    t.pen = defaultStyle := by
  simp [Term.Shows, Bool.and_eq_true] at h
  exact h.1.1.2

theorem Shows_region (t : Term) (grid : Grid) (cursor : Cursor)
    (h : t.Shows grid cursor = true) :
    t.region = fullRegion t.grid.size.rows := by
  simp [Term.Shows, Bool.and_eq_true] at h
  exact h.1.2

theorem Shows_visible (t : Term) (grid : Grid) (cursor : Cursor)
    (h : t.Shows grid cursor = true) :
    t.visible = cursor.visible := by
  simp [Term.Shows, Bool.and_eq_true] at h
  cases hv : cursor.visible
  · simp [hv] at h
    cases ht : t.visible <;> simp_all
  · simp [hv] at h
    exact h.2.1

theorem Shows_pos (t : Term) (grid : Grid) (cursor : Cursor)
    (h : t.Shows grid cursor = true) (hv : cursor.visible = true) :
    t.pos = .known cursor.row cursor.col := by
  simp [Term.Shows, Bool.and_eq_true, hv] at h
  exact h.2.2

theorem Shows_pack (t : Term) (grid : Grid) (cursor : Cursor)
    (hsize : t.grid.size = grid.size)
    (hcells : t.grid.cells = grid.cells)
    (hpen : t.pen = defaultStyle)
    (hregion : t.region = fullRegion t.grid.size.rows)
    (hvis : cursor.visible = true → t.visible = true ∧ t.pos = .known cursor.row cursor.col)
    (hhid : cursor.visible = false → t.visible = false) :
    t.Shows grid cursor = true := by
  unfold Term.Shows
  simp [hsize, hcells, hpen, hregion]
  cases hv : cursor.visible
  · simp [hhid hv]
  · have := hvis hv
    simp [this.1, this.2]

theorem blank_wf_tables (tables : Tables) (size : Size)
    (hstyles : tables.styles.length ≥ 1)
    (h0 : tables.styles[0]? = some defaultStyle) :
    Grid.wf tables (blank size) = true := by
  have hrows : (clampSize size).rows ≥ 1 := by simp [clampSize]; omega
  have hcols : (clampSize size).cols ≥ 1 := by simp [clampSize]; omega
  have hrows' : (clampSize size).rows ≤ 512 := by simp [clampSize]; omega
  have hcols' : (clampSize size).cols ≤ 1024 := by simp [clampSize]; omega
  have hrow :
      (fun row =>
          row.length == (clampSize size).cols && rowOk row &&
            rowSafe tables row && rowBreakOk tables row)
        (List.replicate (clampSize size).cols blankCell) = true := by
    simp [List.length_replicate, blank_row_ok (clampSize size).cols,
      blank_row_safe tables _ hstyles, blank_row_break tables (clampSize size).cols]
  have hall :=
    replicate_all (clampSize size).rows (List.replicate (clampSize size).cols blankCell)
      (fun row =>
        row.length == (clampSize size).cols && rowOk row && rowSafe tables row &&
          rowBreakOk tables row) hrow
  unfold Grid.wf blank
  rw [hall]
  simp [List.length_replicate, hrows, hcols, hrows', hcols', hstyles, h0]

theorem scrollRow_length (grid : Grid) (region : Region) (n row : Nat)
    (hlen : ∀ r, r < grid.size.rows → (grid.cells.getD r []).length = grid.size.cols)
    (hbot : region.bottom ≤ grid.size.rows)
    (hr : row < grid.size.rows) :
    (scrollRow grid region n row).length = grid.size.cols := by
  unfold scrollRow
  by_cases hout : row < region.top || row ≥ region.bottom
  · simp [hout]
    exact hlen row hr
  · simp [hout]
    by_cases hin : row + n < region.bottom
    · simp [hin]
      have : row + n < grid.size.rows := Nat.lt_of_lt_of_le hin hbot
      exact hlen (row + n) this
    · simp [hin, List.length_replicate]

theorem scrollGrid_size (grid : Grid) (region : Region) (n : Nat) :
    (scrollGrid grid region n).size = grid.size :=
  rfl

theorem scrollGrid_cells_length (grid : Grid) (region : Region) (n : Nat) :
    (scrollGrid grid region n).cells.length = grid.size.rows := by
  simp [scrollGrid, List.length_map, List.length_range]

theorem scrollGrid_getD (grid : Grid) (region : Region) (n row : Nat)
    (hr : row < grid.size.rows) :
    (scrollGrid grid region n).cells.getD row [] = scrollRow grid region n row := by
  have hlen : (scrollGrid grid region n).cells.length = grid.size.rows :=
    scrollGrid_cells_length grid region n
  have hrow : row < (scrollGrid grid region n).cells.length := by
    rw [hlen]
    exact hr
  have hget := cells_getD_eq (scrollGrid grid region n) row hrow
  rw [hget]
  simp [scrollGrid, List.getElem_map, List.getElem_range]

theorem scrollGrid_wf (tables : Tables) (grid : Grid) (hint : Scroll)
    (hwf : Grid.wf tables grid = true)
    (hv : scrollValid grid.size hint = true) :
    Grid.wf tables (scrolledGrid grid hint) = true := by
  have hp := wf_unpack tables grid hwf
  have hvalid : hint.top < hint.bottom ∧ hint.bottom ≤ grid.size.rows ∧
      1 ≤ hint.n ∧ hint.n < hint.bottom - hint.top := by
    simp [scrollValid, Bool.and_eq_true] at hv
    exact ⟨hv.1.1.1, hv.1.1.2, hv.1.2, hv.2⟩
  let region : Region := { top := hint.top, bottom := hint.bottom }
  have hlen : ∀ r, r < grid.size.rows → (grid.cells.getD r []).length = grid.size.cols := by
    intro r hr
    have hrow : r < grid.cells.length := by
      rw [hp.2.2.2.2.1]
      exact hr
    have hmem : grid.cells[r] ∈ grid.cells := List.getElem_mem hrow
    have hget := cells_getD_eq grid r hrow
    rw [hget]
    exact (hp.2.2.2.2.2.1 _ hmem).1
  apply wf_pack tables (scrolledGrid grid hint)
  · simpa [scrolledGrid, scrollGrid_size] using hp.1
  · simpa [scrolledGrid, scrollGrid_size] using hp.2.1
  · simpa [scrolledGrid, scrollGrid_size] using hp.2.2.1
  · simpa [scrolledGrid, scrollGrid_size] using hp.2.2.2.1
  · have hsize : (scrolledGrid grid hint).size.rows = grid.size.rows := by
      simp [scrolledGrid, scrollGrid_size]
    rw [hsize]
    simpa [scrolledGrid] using scrollGrid_cells_length grid region hint.n
  · intro row hmem
    have hlenCells : (scrolledGrid grid hint).cells.length = grid.size.rows := by
      simpa [scrolledGrid] using scrollGrid_cells_length grid region hint.n
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    have hiRows : i < grid.size.rows := by
      rw [← hlenCells]
      exact hi
    have hrowEq : row = scrollRow grid region hint.n i := by
      have hgetD := scrollGrid_getD grid region hint.n i hiRows
      have hget' := cells_getD_eq (scrolledGrid grid hint) i hi
      rw [← hget, ← hget']
      simpa [scrolledGrid] using hgetD
    have hsrc (r : Nat) (hr : r < grid.size.rows) :
        (grid.cells.getD r []).length = grid.size.cols ∧
          rowOk (grid.cells.getD r []) = true ∧
          rowSafe tables (grid.cells.getD r []) = true ∧
          rowBreakOk tables (grid.cells.getD r []) = true := by
      have hrow : r < grid.cells.length := by
        rw [hp.2.2.2.2.1]
        exact hr
      have hmem' : grid.cells[r] ∈ grid.cells := List.getElem_mem hrow
      have hinfo := hp.2.2.2.2.2.1 _ hmem'
      have hget' := cells_getD_eq grid r hrow
      rw [hget']
      exact hinfo
    rw [hrowEq]
    refine ⟨scrollRow_length grid region hint.n i hlen hvalid.2.1 hiRows, ?_, ?_, ?_⟩
    · unfold scrollRow
      by_cases hout : i < region.top || i ≥ region.bottom
      · simp [hout]
        exact (hsrc i hiRows).2.1
      · simp [hout]
        by_cases hin : i + hint.n < region.bottom
        · simp [hin]
          exact (hsrc (i + hint.n) (Nat.lt_of_lt_of_le hin hvalid.2.1)).2.1
        · simp [hin]
          exact blank_row_ok grid.size.cols
    · unfold scrollRow
      by_cases hout : i < region.top || i ≥ region.bottom
      · simp [hout]
        exact (hsrc i hiRows).2.2.1
      · simp [hout]
        by_cases hin : i + hint.n < region.bottom
        · simp [hin]
          exact (hsrc (i + hint.n) (Nat.lt_of_lt_of_le hin hvalid.2.1)).2.2.1
        · simp [hin]
          exact blank_row_safe tables grid.size.cols hp.2.2.2.2.2.2.1
    · unfold scrollRow
      by_cases hout : i < region.top || i ≥ region.bottom
      · simp [hout]
        exact (hsrc i hiRows).2.2.2
      · simp [hout]
        by_cases hin : i + hint.n < region.bottom
        · simp [hin]
          exact (hsrc (i + hint.n) (Nat.lt_of_lt_of_le hin hvalid.2.1)).2.2.2
        · simp [hin]
          exact blank_row_break tables grid.size.cols
  · exact hp.2.2.2.2.2.2.1
  · exact hp.2.2.2.2.2.2.2

theorem run_hide (adv : Adversary) (t : Term) :
    Term.run adv t [.hideCursor] =
      { clearPending t with visible := false, step := t.step + 1 } := by
  simp [Term.run, Term.stepOp, applyOp, clearPending]

theorem run_show (adv : Adversary) (t : Term) :
    Term.run adv t [.showCursor] =
      { clearPending t with visible := true, step := t.step + 1 } := by
  simp [Term.run, Term.stepOp, applyOp, clearPending]

theorem run_beginSync (adv : Adversary) (t : Term) :
    Term.run adv t [.beginSync] = { clearPending t with step := t.step + 1 } := by
  simp [Term.run, Term.stepOp, applyOp, clearPending]

theorem run_endSync (adv : Adversary) (t : Term) :
    Term.run adv t [.endSync] = { clearPending t with step := t.step + 1 } := by
  simp [Term.run, Term.stepOp, applyOp, clearPending]

theorem run_setScrollRegion (adv : Adversary) (t : Term) (top bottom : Nat)
    (ht : top < bottom) (hb : bottom ≤ t.grid.size.rows) :
    Term.run adv t [.setScrollRegion top bottom] =
      { clearPending t with
          region := { top, bottom }
          pos := .arbitrary 0
          step := t.step + 1 } := by
  simp [Term.run, Term.stepOp, applyOp, ht, hb, clearPending]

theorem run_scrollUp (adv : Adversary) (t : Term) (n : Nat) :
    Term.run adv t [.scrollUp n] =
      { clearPending t with
          grid := scrollGrid t.grid t.region n
          pos := .arbitrary t.rowOf
          step := t.step + 1 } := by
  simp [Term.run, Term.stepOp, applyOp, clearPending]

theorem run_resetScrollRegion (adv : Adversary) (t : Term) :
    Term.run adv t [.resetScrollRegion] =
      { clearPending t with
          region := fullRegion t.grid.size.rows
          pos := .arbitrary 0
          step := t.step + 1 } := by
  simp [Term.run, Term.stepOp, applyOp, clearPending]

theorem sgrParams_ne_nil (src dst : Style)
    (hs : styleOk src = true) (hd : styleOk dst = true)
    (hne : (src == dst) = false) (hnd : (dst == defaultStyle) = false) :
    sgrParams src dst ≠ [] := by
  intro hempty
  have hsound := sgrParams_sound src dst hs hd hne hnd
  rw [hempty] at hsound
  simp [applySgr] at hsound
  have : (src == dst) = true := by
    simp [hsound]
  simp [this] at hne

theorem styleTransition_producible (src dst : Style)
    (hs : styleOk src = true) (hd : styleOk dst = true) :
    producible (styleTransition src dst) = true := by
  unfold styleTransition producible
  by_cases he : (src == dst) = true
  · simp [he]
  · have he' : (src == dst) = false := by
      cases h : src == dst <;> simp_all
    by_cases hdft : (dst == defaultStyle) = true
    · simp [he', hdft, Op.producible]
    · have hd' : (dst == defaultStyle) = false := by
        cases h : dst == defaultStyle <;> simp_all
      have hne := sgrParams_ne_nil src dst hs hd he' hd'
      simp [he', hd', Op.producible, hne]

theorem producible_append (left right : List Op)
    (hl : producible left = true) (hr : producible right = true) :
    producible (left ++ right) = true := by
  simp [producible, List.all_eq_true] at hl hr ⊢
  exact ⟨hl, hr⟩

theorem producible_cons (op : Op) (rest : List Op)
    (hop : op.producible = true) (hrest : producible rest = true) :
    producible (op :: rest) = true := by
  simp [producible, List.all_eq_true] at hrest ⊢
  exact ⟨hop, hrest⟩

theorem motion_producible (pos : Pos) (row col : Nat) :
    producible (motion pos row col) = true := by
  cases pos with
  | arbitrary r => simp [motion, producible, Op.producible]
  | known r c =>
    by_cases hsame : r = row ∧ c = col
    · simp [motion, hsame.1, hsame.2, producible]
    · by_cases hfwd : r = row ∧ c < col
      · have hm : motion (.known r c) row col = [.cuf (col - c)] := by
          simp [motion, hfwd.1, hfwd.2]
          exact Nat.ne_of_lt hfwd.2
        rw [hm]
        simp [producible, Op.producible]
        omega
      · have hm : motion (.known r c) row col = [.cup row col] := by
          simp [motion, hsame, hfwd]
        rw [hm]
        simp [producible, Op.producible]

theorem glyphChars_safe (tables : Tables) (cell : Cell)
    (h : cellOk tables cell = true) (ht : cell.kind ≠ .tail) :
    (glyphChars tables cell.glyph).all (fun c => !unsafeScalar c) = true := by
  obtain ⟨text, htext, hsafe, _, _, _, _, _⟩ := cellOk_glyph tables cell h ht
  rw [glyphChars_of_text tables cell.glyph text htext]
  exact hsafe

theorem writes_producible (chars : List Char)
    (h : chars.all (fun c => !unsafeScalar c) = true) :
    producible (chars.map Op.write) = true := by
  simp [producible, List.all_eq_true] at h ⊢
  intro c hc
  simpa [Op.producible] using h c hc

theorem rowPaint_producible (tables : Tables) (pen : Pen) (next : Grid) (row col : Nat)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hpen : styleOk pen.style = true)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (htail : (cellAt next row col).kind ≠ .tail) :
    producible ((rowPaint tables pen next row col).ops.drop pen.ops.length) = true := by
  have hdst : styleOk (styleAt tables (cellAt next row col).style) = true :=
    rowPaint_style_ok tables next row col hn hstyles hr hc htail
  have hsafe :=
    glyphChars_safe tables (cellAt next row col) (cell_ok_at tables next row col hn hr hc) htail
  rw [rowPaint_newOps]
  exact producible_append _ _
    (producible_append _ _ (motion_producible pen.pos row col)
      (styleTransition_producible pen.style _ hpen hdst))
    (writes_producible _ hsafe)

theorem paintCols_producible (tables : Tables) (prev next : Grid) (row last : Nat)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hr : row < next.size.rows)
    (hlast : last ≤ next.size.cols) :
    ∀ n pen col, last - col = n → styleOk pen.style = true →
      producible ((paintCols tables prev next row last pen col).ops.drop pen.ops.length) = true := by
  intro n
  induction n with
  | zero =>
    intro pen col hnlen _hpen
    have hge : col ≥ last := by omega
    simp [paintCols_ge tables prev next row last pen col hge, producible]
  | succ n ih =>
    intro pen col hnlen hpen
    by_cases hge : col ≥ last
    · simp [paintCols_ge tables prev next row last pen col hge, producible]
    · have hlt : col < last := Nat.lt_of_not_ge hge
      have hcol : col < next.size.cols := Nat.lt_of_lt_of_le hlt hlast
      by_cases hskip : rowSkip prev next row col = true
      · rw [paintCols_skip tables prev next row last pen col hge hskip]
        exact ih pen (col + 1) (by omega) hpen
      · have hskip' : rowSkip prev next row col = false := by
          cases hs : rowSkip prev next row col <;> simp_all
        by_cases herase : rowErase next row col last = true
        · rw [paintCols_erase tables prev next row last pen col hge hskip' herase]
          have hdrop :
              (emitOps (setPen (moveTo pen row col) defaultStyle) [.eraseLine]).ops.drop
                  pen.ops.length =
                motion pen.pos row col ++ styleTransition pen.style defaultStyle ++
                  [.eraseLine] := by
            simp [emitOps, setPen, moveTo, List.append_assoc]
          rw [hdrop]
          exact producible_append _ _
            (producible_append _ _ (motion_producible pen.pos row col)
              (styleTransition_producible pen.style defaultStyle hpen styleOk_default))
            (by simp [producible, Op.producible])
        · have herase' : rowErase next row col last = false := by
            cases he : rowErase next row col last <;> simp_all
          have htail : (cellAt next row col).kind ≠ .tail :=
            (rowSkip_false prev next row col hskip').2
          rw [paintCols_paint tables prev next row last pen col hge hskip' herase']
          obtain ⟨mid, hmid⟩ := rowPaint_extends tables pen next row col
          obtain ⟨extra, hextra⟩ :=
            paintCols_extends tables prev next row last (last - (col + 1))
              (rowPaint tables pen next row col) (col + 1) rfl
          have hdrop :
              (paintCols tables prev next row last (rowPaint tables pen next row col)
                  (col + 1)).ops.drop pen.ops.length =
                mid ++ extra := by
            rw [hextra, hmid]
            simp [List.append_assoc]
          have hmidP : producible mid = true := by
            have : mid = (rowPaint tables pen next row col).ops.drop pen.ops.length := by
              rw [hmid]
              simp
            rw [this]
            exact rowPaint_producible tables pen next row col hn hstyles hpen hr hcol htail
          have hstyle' : styleOk (rowPaint tables pen next row col).style = true := by
            rw [rowPaint_style]
            exact rowPaint_style_ok tables next row col hn hstyles hr hcol htail
          have hextraP : producible extra = true := by
            have := ih (rowPaint tables pen next row col) (col + 1) (by omega) hstyle'
            have hdrop1 :
                (paintCols tables prev next row last (rowPaint tables pen next row col)
                    (col + 1)).ops.drop (rowPaint tables pen next row col).ops.length =
                  extra := by
              rw [hextra]
              simp
            rwa [hdrop1] at this
          rw [hdrop]
          exact producible_append _ _ hmidP hextraP

theorem paintCols_styleOk (tables : Tables) (prev next : Grid) (row last : Nat)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hr : row < next.size.rows)
    (hlast : last ≤ next.size.cols) :
    ∀ n pen col, last - col = n → styleOk pen.style = true →
      styleOk (paintCols tables prev next row last pen col).style = true := by
  intro n
  induction n with
  | zero =>
    intro pen col hnlen hpen
    have hge : col ≥ last := by omega
    simpa [paintCols_ge tables prev next row last pen col hge] using hpen
  | succ n ih =>
    intro pen col hnlen hpen
    by_cases hge : col ≥ last
    · simpa [paintCols_ge tables prev next row last pen col hge] using hpen
    · have hlt : col < last := Nat.lt_of_not_ge hge
      have hcol : col < next.size.cols := Nat.lt_of_lt_of_le hlt hlast
      by_cases hskip : rowSkip prev next row col = true
      · rw [paintCols_skip tables prev next row last pen col hge hskip]
        exact ih pen (col + 1) (by omega) hpen
      · have hskip' : rowSkip prev next row col = false := by
          cases hs : rowSkip prev next row col <;> simp_all
        by_cases herase : rowErase next row col last = true
        · rw [paintCols_erase tables prev next row last pen col hge hskip' herase]
          simp [emitOps, setPen, moveTo]
          exact styleOk_default
        · have herase' : rowErase next row col last = false := by
            cases he : rowErase next row col last <;> simp_all
          have htail : (cellAt next row col).kind ≠ .tail :=
            (rowSkip_false prev next row col hskip').2
          rw [paintCols_paint tables prev next row last pen col hge hskip' herase']
          have hstyle' : styleOk (rowPaint tables pen next row col).style = true := by
            rw [rowPaint_style]
            exact styleAt_ok tables (cellAt next row col).style hstyles
              (cell_style_lt tables next row col hn hr hcol htail)
          exact ih (rowPaint tables pen next row col) (col + 1) (by omega) hstyle'

theorem frameRows_styleOk (tables : Tables) (prev next : Grid) (pen : Pen)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hpen : styleOk pen.style = true) :
    styleOk (frameRows tables pen prev next).style = true := by
  have hwalk : ∀ n pen row, next.size.rows - row = n → styleOk pen.style = true →
      styleOk (frameRows.walk tables prev next pen row).style = true := by
    intro n
    induction n with
    | zero =>
      intro pen row hnlen hpen
      have hge : row ≥ next.size.rows := by omega
      simpa [frameRows_walk_ge tables prev next pen row hge] using hpen
    | succ n ih =>
      intro pen row hnlen hpen
      by_cases hge : row ≥ next.size.rows
      · simpa [frameRows_walk_ge tables prev next pen row hge] using hpen
      · have hr : row < next.size.rows := Nat.lt_of_not_ge hge
        rw [frameRows_walk_step tables prev next pen row hge]
        have hstyle' :=
          paintCols_styleOk tables prev next row (rowLast prev next row) hn hstyles hr
            (rowLast_le prev next row) (rowLast prev next row - 0) pen 0 rfl hpen
        exact ih _ (row + 1) (by omega) hstyle'
  exact hwalk (next.size.rows - 0) pen 0 rfl hpen

theorem frameRows_producible (tables : Tables) (prev next : Grid) (pen : Pen)
    (hn : Grid.wf tables next = true)
    (hstyles : stylesOk tables = true)
    (hpen : styleOk pen.style = true) :
    producible ((frameRows tables pen prev next).ops.drop pen.ops.length) = true := by
  have hwalk : ∀ n pen row, next.size.rows - row = n → styleOk pen.style = true →
      producible ((frameRows.walk tables prev next pen row).ops.drop pen.ops.length) = true := by
    intro n
    induction n with
    | zero =>
      intro pen row hnlen _hpen
      have hge : row ≥ next.size.rows := by omega
      simp [frameRows_walk_ge tables prev next pen row hge, producible]
    | succ n ih =>
      intro pen row hnlen hpen
      by_cases hge : row ≥ next.size.rows
      · simp [frameRows_walk_ge tables prev next pen row hge, producible]
      · have hr : row < next.size.rows := Nat.lt_of_not_ge hge
        rw [frameRows_walk_step tables prev next pen row hge]
        let last := rowLast prev next row
        let painted := paintCols tables prev next row last pen 0
        obtain ⟨mid, hmid⟩ :=
          paintCols_extends tables prev next row last (last - 0) pen 0 rfl
        obtain ⟨extra, hextra⟩ :=
          frameRows_walk_extends tables prev next (next.size.rows - (row + 1)) painted (row + 1)
            rfl
        have hdrop :
            (frameRows.walk tables prev next painted (row + 1)).ops.drop pen.ops.length =
              mid ++ extra := by
          rw [hextra, hmid]
          simp [List.append_assoc]
        have hmidP : producible mid = true := by
          have := paintCols_producible tables prev next row last hn hstyles hr
            (rowLast_le prev next row) (last - 0) pen 0 rfl hpen
          have hdropMid : painted.ops.drop pen.ops.length = mid := by
            rw [hmid]
            simp
          rwa [hdropMid] at this
        have hstyle' : styleOk painted.style = true :=
          paintCols_styleOk tables prev next row last hn hstyles hr
            (rowLast_le prev next row) (last - 0) pen 0 rfl hpen
        have hextraP : producible extra = true := by
          have := ih painted (row + 1) (by omega) hstyle'
          have hdrop1 :
              (frameRows.walk tables prev next painted (row + 1)).ops.drop painted.ops.length =
                extra := by
            rw [hextra]
            simp
          rwa [hdrop1] at this
        rw [hdrop]
        exact producible_append _ _ hmidP hextraP
  exact hwalk (next.size.rows - 0) pen 0 rfl hpen

theorem hide_producible : producible [.hideCursor] = true := by
  simp [producible, Op.producible]

theorem show_producible : producible [.showCursor] = true := by
  simp [producible, Op.producible]

theorem beginSync_producible : producible [.beginSync] = true := by
  simp [producible, Op.producible]

theorem endSync_producible : producible [.endSync] = true := by
  simp [producible, Op.producible]

theorem sgrReset_producible : producible [.sgrReset] = true := by
  simp [producible, Op.producible]

theorem scroll_producible (size : Size) (hint : Scroll) (hv : scrollValid size hint = true) :
    producible [.setScrollRegion hint.top hint.bottom, .scrollUp hint.n, .resetScrollRegion] =
      true := by
  simp [scrollValid, Bool.and_eq_true] at hv
  simp [producible, Op.producible, hv.1.1.1, hv.1.2]

theorem clear_not_mem_hide : Op.clear ∉ [.hideCursor] := by
  simp

def keepsRegion (op : Op) : Bool :=
  match op with
  | .setScrollRegion _ _ => false
  | .resetScrollRegion => false
  | _ => true

def keepsVisible (op : Op) : Bool :=
  match op with
  | .hideCursor => false
  | .showCursor => false
  | _ => true

theorem paintCell_region (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary) :
    (paintCell t row col width glyph styleIx adv).region = t.region := by
  unfold paintCell
  split
  · rfl
  · split <;> rfl

theorem paintText_region (adv : Adversary) (t : Term) (row col : Nat) (raw : String) :
    (paintText adv t row col raw).region = t.region := by
  simp [paintText, paintCell_region]

theorem applyWrite_region (adv : Adversary) (t : Term) (c : Char) :
    (applyWrite adv t c).region = t.region := by
  unfold applyWrite
  split
  · simp [paintText_region]
  · dsimp
    split
    · rfl
    · simp [paintText_region]

theorem eraseCols_region (adv : Adversary) (row styleIx : Nat) (t : Term) (cols : List Nat) :
    (eraseCols adv row styleIx t cols).region = t.region := by
  induction cols generalizing t with
  | nil => rfl
  | cons c rest ih =>
    simp [eraseCols, ih, paintCell_region]

theorem eraseFrom_region (adv : Adversary) (t : Term) (row col : Nat) :
    (eraseFrom adv t row col).region = t.region := by
  unfold eraseFrom
  split
  · rfl
  · simp [eraseCols_region]

theorem stepOp_region (adv : Adversary) (t : Term) (op : Op) (h : keepsRegion op = true) :
    (t.stepOp adv op).region = t.region := by
  cases op with
  | write c => simp [Term.stepOp, applyOp, applyWrite_region]
  | sgrReset => simp [Term.stepOp, applyOp, clearPending]
  | sgr ps => simp [Term.stepOp, applyOp, clearPending]
  | cup r c => simp [Term.stepOp, applyOp, clearPending]
  | cuf n =>
    simp [Term.stepOp, applyOp]
    cases t.pos <;> simp [clearPending]
  | eraseLine => simp [Term.stepOp, applyOp, eraseFrom_region, clearPending]
  | clear => simp [Term.stepOp, applyOp, clearPending]
  | hideCursor => simp [Term.stepOp, applyOp, clearPending]
  | showCursor => simp [Term.stepOp, applyOp, clearPending]
  | beginSync => simp [Term.stepOp, applyOp, clearPending]
  | endSync => simp [Term.stepOp, applyOp, clearPending]
  | setScrollRegion a b => simp [keepsRegion] at h
  | scrollUp n => simp [Term.stepOp, applyOp, clearPending]
  | resetScrollRegion => simp [keepsRegion] at h

theorem run_region (adv : Adversary) (t : Term) (ops : List Op)
    (h : ops.all keepsRegion = true) :
    (Term.run adv t ops).region = t.region := by
  induction ops generalizing t with
  | nil => rfl
  | cons op rest ih =>
    have hop := (List.all_eq_true.mp h) op (by simp)
    have hrest : rest.all keepsRegion = true := by
      apply List.all_eq_true.mpr
      intro x hx
      exact (List.all_eq_true.mp h) x (List.mem_cons_of_mem _ hx)
    have hr : (t.stepOp adv op).region = t.region := stepOp_region adv t op hop
    simp [Term.run, ih _ hrest, hr]

theorem paintCell_visible (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary) :
    (paintCell t row col width glyph styleIx adv).visible = t.visible := by
  unfold paintCell
  split
  · rfl
  · split <;> rfl

theorem paintText_visible (adv : Adversary) (t : Term) (row col : Nat) (raw : String) :
    (paintText adv t row col raw).visible = t.visible := by
  simp [paintText, paintCell_visible]

theorem applyWrite_visible (adv : Adversary) (t : Term) (c : Char) :
    (applyWrite adv t c).visible = t.visible := by
  unfold applyWrite
  split
  · simp [paintText_visible]
  · dsimp
    split
    · rfl
    · simp [paintText_visible]

theorem eraseCols_visible (adv : Adversary) (row styleIx : Nat) (t : Term) (cols : List Nat) :
    (eraseCols adv row styleIx t cols).visible = t.visible := by
  induction cols generalizing t with
  | nil => rfl
  | cons c rest ih =>
    simp [eraseCols, ih, paintCell_visible]

theorem eraseFrom_visible (adv : Adversary) (t : Term) (row col : Nat) :
    (eraseFrom adv t row col).visible = t.visible := by
  unfold eraseFrom
  split
  · rfl
  · simp [eraseCols_visible]

theorem stepOp_visible (adv : Adversary) (t : Term) (op : Op) (h : keepsVisible op = true) :
    (t.stepOp adv op).visible = t.visible := by
  cases op with
  | write c => simp [Term.stepOp, applyOp, applyWrite_visible]
  | sgrReset => simp [Term.stepOp, applyOp, clearPending]
  | sgr ps => simp [Term.stepOp, applyOp, clearPending]
  | cup r c => simp [Term.stepOp, applyOp, clearPending]
  | cuf n =>
    simp [Term.stepOp, applyOp]
    cases t.pos <;> simp [clearPending]
  | eraseLine => simp [Term.stepOp, applyOp, eraseFrom_visible, clearPending]
  | clear => simp [Term.stepOp, applyOp, clearPending]
  | hideCursor => simp [keepsVisible] at h
  | showCursor => simp [keepsVisible] at h
  | beginSync => simp [Term.stepOp, applyOp, clearPending]
  | endSync => simp [Term.stepOp, applyOp, clearPending]
  | setScrollRegion a b =>
    simp [Term.stepOp, applyOp]
    split <;> simp [clearPending]
  | scrollUp n => simp [Term.stepOp, applyOp, clearPending]
  | resetScrollRegion => simp [Term.stepOp, applyOp, clearPending]

theorem run_visible (adv : Adversary) (t : Term) (ops : List Op)
    (h : ops.all keepsVisible = true) :
    (Term.run adv t ops).visible = t.visible := by
  induction ops generalizing t with
  | nil => rfl
  | cons op rest ih =>
    have hop := (List.all_eq_true.mp h) op (by simp)
    have hrest : rest.all keepsVisible = true := by
      apply List.all_eq_true.mpr
      intro x hx
      exact (List.all_eq_true.mp h) x (List.mem_cons_of_mem _ hx)
    have hv : (t.stepOp adv op).visible = t.visible := stepOp_visible adv t op hop
    simp [Term.run, ih _ hrest, hv]

theorem motion_keepsRegion (pos : Pos) (row col : Nat) :
    (motion pos row col).all keepsRegion = true := by
  cases pos with
  | arbitrary r => simp [motion, keepsRegion]
  | known r c =>
    simp [motion]
    split <;> simp [keepsRegion]

theorem motion_keepsVisible (pos : Pos) (row col : Nat) :
    (motion pos row col).all keepsVisible = true := by
  cases pos with
  | arbitrary r => simp [motion, keepsVisible]
  | known r c =>
    simp [motion]
    split <;> simp [keepsVisible]

theorem frameHideOrSync_ops (pen : Pen) (caps : Caps) :
    (frameHideOrSync pen caps).ops = pen.ops ∨
      (frameHideOrSync pen caps).ops = pen.ops ++ [.beginSync] ∨
        (frameHideOrSync pen caps).ops = pen.ops ++ [.hideCursor] := by
  unfold frameHideOrSync
  split
  · exact Or.inr (Or.inl (by simp [emitOps]))
  · split
    · exact Or.inr (Or.inr (by simp [emitOps]))
    · exact Or.inl rfl

theorem frameHideOrSync_style (pen : Pen) (caps : Caps) :
    (frameHideOrSync pen caps).style = pen.style := by
  unfold frameHideOrSync
  split
  · simp [emitOps]
  · split
    · simp [emitOps]
    · rfl

theorem frameHideOrSync_pos (pen : Pen) (caps : Caps) :
    (frameHideOrSync pen caps).pos = pen.pos := by
  unfold frameHideOrSync
  split
  · simp [emitOps]
  · split
    · simp [emitOps]
    · rfl

theorem frameHideOrSync_visible (pen : Pen) (caps : Caps) :
    (caps.sync = true → (frameHideOrSync pen caps).visible = pen.visible) ∧
      (caps.sync = false → (frameHideOrSync pen caps).visible = false) := by
  unfold frameHideOrSync
  constructor
  · intro hs
    simp [hs, emitOps]
  · intro hs
    simp [hs]
    split
    · rfl
    · cases hv : pen.visible <;> simp_all

theorem run_hideOrSync (adv : Adversary) (t : Term) (pen : Pen) (caps : Caps)
    (_hpen : t.pen = pen.style) (hvis : t.visible = pen.visible) :
    let pen' := frameHideOrSync pen caps
    let t' := Term.run adv t (pen'.ops.drop pen.ops.length)
    t'.grid = t.grid ∧
      t'.pen = t.pen ∧
      t'.pos = t.pos ∧
      t'.region = t.region ∧
      t'.tables = t.tables ∧
      t'.visible = pen'.visible ∧
      (pen'.ops = pen.ops ∨ t'.pending = []) := by
  unfold frameHideOrSync
  split
  · simp [emitOps, run_beginSync, clearPending, hvis]
  · split
    · simp [emitOps, run_hide, clearPending]
    · simp [Term.run, hvis]

theorem frameScroll_ops (pen : Pen) (prev : Grid) (hint : Option Scroll) :
    (frameScroll pen prev hint).1.ops = pen.ops ∨
      ∃ h, hint = some h ∧ scrollValid prev.size h = true ∧
        (frameScroll pen prev hint).1.ops =
          pen.ops ++ [.setScrollRegion h.top h.bottom, .scrollUp h.n, .resetScrollRegion] := by
  match hint with
  | none =>
    simp [frameScroll]
  | some h =>
    by_cases hv : scrollValid prev.size h = true
    · simp [frameScroll, hv, emitOps]
    · have hv' : scrollValid prev.size h = false := by
        cases hs : scrollValid prev.size h <;> simp_all
      simp [frameScroll, hv']

theorem frameScroll_style (pen : Pen) (prev : Grid) (hint : Option Scroll) :
    (frameScroll pen prev hint).1.style = pen.style := by
  match hint with
  | none => simp [frameScroll]
  | some h =>
    by_cases hv : scrollValid prev.size h = true
    · simp [frameScroll, hv, emitOps]
    · have hv' : scrollValid prev.size h = false := by
        cases hs : scrollValid prev.size h <;> simp_all
      simp [frameScroll, hv']

theorem frameScroll_visible (pen : Pen) (prev : Grid) (hint : Option Scroll) :
    (frameScroll pen prev hint).1.visible = pen.visible := by
  match hint with
  | none => simp [frameScroll]
  | some h =>
    by_cases hv : scrollValid prev.size h = true
    · simp [frameScroll, hv, emitOps]
    · have hv' : scrollValid prev.size h = false := by
        cases hs : scrollValid prev.size h <;> simp_all
      simp [frameScroll, hv']

theorem frameScroll_pos (pen : Pen) (prev : Grid) (hint : Option Scroll) :
    (frameScroll pen prev hint).1.pos = pen.pos ∨
      (frameScroll pen prev hint).1.pos = .arbitrary 0 := by
  match hint with
  | none =>
    simp [frameScroll]
  | some h =>
    by_cases hv : scrollValid prev.size h = true
    · simp [frameScroll, hv]
    · have hv' : scrollValid prev.size h = false := by
        cases hs : scrollValid prev.size h <;> simp_all
      simp [frameScroll, hv']

theorem run_scroll (adv : Adversary) (t : Term) (hint : Scroll)
    (hv : scrollValid t.grid.size hint = true)
    (hregion : t.region = fullRegion t.grid.size.rows) :
    let ops := [.setScrollRegion hint.top hint.bottom, .scrollUp hint.n, .resetScrollRegion]
    let t' := Term.run adv t ops
    t'.grid = scrolledGrid t.grid hint ∧
      t'.pen = t.pen ∧
      t'.pos = .arbitrary 0 ∧
      t'.region = fullRegion t.grid.size.rows ∧
      t'.visible = t.visible ∧
      t'.tables = t.tables ∧
      t'.pending = [] ∧
      t'.grid.size = t.grid.size := by
  simp [scrollValid, Bool.and_eq_true] at hv
  have hset :=
    run_setScrollRegion adv t hint.top hint.bottom hv.1.1.1 (by
      simpa [hregion, fullRegion] using hv.1.1.2)
  let t1 := Term.run adv t [.setScrollRegion hint.top hint.bottom]
  have ht1 : t1 = { clearPending t with
      region := { top := hint.top, bottom := hint.bottom }
      pos := .arbitrary 0
      step := t.step + 1 } := hset
  have hscroll := run_scrollUp adv t1 hint.n
  let t2 := Term.run adv t1 [.scrollUp hint.n]
  have ht2 : t2 = { clearPending t1 with
      grid := scrollGrid t1.grid t1.region hint.n
      pos := .arbitrary t1.rowOf
      step := t1.step + 1 } := hscroll
  have hreset := run_resetScrollRegion adv t2
  have hrun :
      Term.run adv t [.setScrollRegion hint.top hint.bottom, .scrollUp hint.n, .resetScrollRegion] =
        Term.run adv t2 [.resetScrollRegion] := by
    simp [Term.run, t1, t2]
  dsimp
  rw [hrun, hreset, ht2, ht1]
  simp [scrolledGrid, scrollGrid, clearPending, fullRegion, hregion]

theorem run_penReset (adv : Adversary) (t : Term) (pen : Pen)
    (hpen : t.pen = pen.style)
    (_hok : styleOk t.pen = true) :
    let pen' := framePenReset pen
    let t' := Term.run adv t (pen'.ops.drop pen.ops.length)
    t'.grid = t.grid ∧
      t'.pen = defaultStyle ∧
      t'.pos = t.pos ∧
      t'.region = t.region ∧
      t'.visible = t.visible ∧
      t'.tables = t.tables ∧
      pen'.style = defaultStyle ∧
      pen'.pos = pen.pos ∧
      pen'.visible = pen.visible := by
  unfold framePenReset setPen styleTransition
  by_cases he : (pen.style == defaultStyle) = true
  · have hdef : pen.style = defaultStyle := beq_eq he
    simp [hdef, Term.run, hpen]
  · have hne : pen.style ≠ defaultStyle := by
      intro h
      simp [h] at he
    simp [hne]
    have hrun := run_sgrReset adv t
    rw [hrun]
    simp [clearPending]

theorem run_moveTo (adv : Adversary) (t : Term) (pen : Pen) (row col : Nat)
    (hpos : PosAgrees t.pos pen.pos)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols) :
    let t' := Term.run adv t (motion pen.pos row col)
    t'.grid = t.grid ∧
      t'.pen = t.pen ∧
      t'.pos = .known row col ∧
      t'.region = t.region ∧
      t'.visible = t.visible ∧
      t'.tables = t.tables := by
  cases hpos with
  | inl heq =>
    have hmove := motion_sound adv t row col hr hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← heq]
      exact run_motion_grid adv t row col
    · rw [← heq]
      exact run_pen_move adv t _ (motion_move t.pos row col)
    · rw [← heq]
      exact hmove
    · exact run_region adv t _ (motion_keepsRegion pen.pos row col)
    · exact run_visible adv t _ (motion_keepsVisible pen.pos row col)
    · rw [← heq]
      exact run_tables_motion adv t _ (motion_ops t.pos row col)
  | inr harb =>
    obtain ⟨r, hrpos⟩ := harb
    have hrun := run_arbitrary_motion_irrel adv t r row col []
    simp [List.append_nil] at hrun
    rw [hrpos, hrun]
    have hmove := motion_sound adv { t with pos := .arbitrary r } row col (by simpa using hr)
      (by simpa using hc)
    refine ⟨?_, ?_, hmove, ?_, ?_, ?_⟩
    · exact run_motion_grid adv { t with pos := .arbitrary r } row col
    · exact run_pen_move adv { t with pos := .arbitrary r } _
        (motion_move (.arbitrary r) row col)
    · exact run_region adv { t with pos := .arbitrary r } _
        (motion_keepsRegion (.arbitrary r) row col)
    · exact run_visible adv { t with pos := .arbitrary r } _
        (motion_keepsVisible (.arbitrary r) row col)
    · exact run_tables_motion adv { t with pos := .arbitrary r } _
        (motion_ops (.arbitrary r) row col)

theorem all_append {p : Op → Bool} (left right : List Op)
    (hl : left.all p = true) (hr : right.all p = true) :
    (left ++ right).all p = true := by
  simp [List.all_append, hl, hr]

theorem not_mem_append (left right : List Op)
    (hl : Op.clear ∉ left) (hr : Op.clear ∉ right) :
    Op.clear ∉ left ++ right := by
  simp [List.mem_append, hl, hr]

theorem styleTransition_all (p : Op → Bool) (src dst : Style)
    (hs : p .sgrReset = true) (hg : ∀ params, p (.sgr params) = true) :
    (styleTransition src dst).all p = true := by
  unfold styleTransition
  split
  · simp
  · split
    · simp [hs]
    · simp [hg]

theorem writes_all (p : Op → Bool) (chars : List Char) (hw : ∀ c, p (.write c) = true) :
    (chars.map Op.write).all p = true := by
  induction chars with
  | nil => simp
  | cons c rest ih => simp [hw c, ih]

theorem keepsRegion_sgrReset : keepsRegion .sgrReset = true := rfl
theorem keepsRegion_sgr (params : List Nat) : keepsRegion (.sgr params) = true := rfl
theorem keepsRegion_write (c : Char) : keepsRegion (.write c) = true := rfl
theorem keepsRegion_erase : keepsRegion .eraseLine = true := rfl
theorem keepsVisible_sgrReset : keepsVisible .sgrReset = true := rfl
theorem keepsVisible_sgr (params : List Nat) : keepsVisible (.sgr params) = true := rfl
theorem keepsVisible_write (c : Char) : keepsVisible (.write c) = true := rfl
theorem keepsVisible_erase : keepsVisible .eraseLine = true := rfl

theorem motion_no_clear (pos : Pos) (row col : Nat) : Op.clear ∉ motion pos row col := by
  cases pos with
  | arbitrary r => simp [motion]
  | known r c =>
    simp [motion]
    split <;> simp

theorem styleTransition_no_clear (src dst : Style) : Op.clear ∉ styleTransition src dst := by
  unfold styleTransition
  split
  · simp
  · split <;> simp

theorem writes_no_clear (chars : List Char) : Op.clear ∉ chars.map Op.write := by
  induction chars with
  | nil => simp
  | cons c rest ih => simp [ih]

theorem rowPaint_ops_safe (tables : Tables) (pen : Pen) (next : Grid) (row col : Nat) :
    let ops := (rowPaint tables pen next row col).ops.drop pen.ops.length
    ops.all keepsRegion = true ∧ ops.all keepsVisible = true ∧ Op.clear ∉ ops := by
  rw [rowPaint_newOps]
  refine ⟨?_, ?_, ?_⟩
  · exact all_append _ _
      (all_append _ _ (motion_keepsRegion pen.pos row col)
        (styleTransition_all keepsRegion _ _ keepsRegion_sgrReset keepsRegion_sgr))
      (writes_all keepsRegion _ keepsRegion_write)
  · exact all_append _ _
      (all_append _ _ (motion_keepsVisible pen.pos row col)
        (styleTransition_all keepsVisible _ _ keepsVisible_sgrReset keepsVisible_sgr))
      (writes_all keepsVisible _ keepsVisible_write)
  · exact not_mem_append _ _
      (not_mem_append _ _ (motion_no_clear pen.pos row col) (styleTransition_no_clear _ _))
      (writes_no_clear _)

theorem erase_ops_safe (pen : Pen) (row col : Nat) :
    let ops :=
      (emitOps (setPen (moveTo pen row col) defaultStyle) [.eraseLine]).ops.drop pen.ops.length
    ops.all keepsRegion = true ∧ ops.all keepsVisible = true ∧ Op.clear ∉ ops := by
  have hdrop :
      (emitOps (setPen (moveTo pen row col) defaultStyle) [.eraseLine]).ops.drop pen.ops.length =
        motion pen.pos row col ++ styleTransition pen.style defaultStyle ++ [.eraseLine] := by
    simp [emitOps, setPen, moveTo, List.append_assoc]
  dsimp
  rw [hdrop]
  refine ⟨?_, ?_, ?_⟩
  · exact all_append _ _
      (all_append _ _ (motion_keepsRegion pen.pos row col)
        (styleTransition_all keepsRegion _ _ keepsRegion_sgrReset keepsRegion_sgr))
      (by simp [keepsRegion])
  · exact all_append _ _
      (all_append _ _ (motion_keepsVisible pen.pos row col)
        (styleTransition_all keepsVisible _ _ keepsVisible_sgrReset keepsVisible_sgr))
      (by simp [keepsVisible])
  · exact not_mem_append _ _
      (not_mem_append _ _ (motion_no_clear pen.pos row col) (styleTransition_no_clear _ _))
      (by simp)

theorem paintCols_ops_safe (tables : Tables) (prev next : Grid) (row last : Nat) :
    ∀ n pen col, last - col = n →
      let ops := (paintCols tables prev next row last pen col).ops.drop pen.ops.length
      ops.all keepsRegion = true ∧ ops.all keepsVisible = true ∧ Op.clear ∉ ops := by
  intro n
  induction n with
  | zero =>
    intro pen col hnlen
    have hge : col ≥ last := by omega
    simp [paintCols_ge tables prev next row last pen col hge]
  | succ n ih =>
    intro pen col hnlen
    by_cases hge : col ≥ last
    · simp [paintCols_ge tables prev next row last pen col hge]
    · by_cases hskip : rowSkip prev next row col = true
      · rw [paintCols_skip tables prev next row last pen col hge hskip]
        exact ih pen (col + 1) (by omega)
      · have hskip' : rowSkip prev next row col = false := by
          cases hs : rowSkip prev next row col <;> simp_all
        by_cases herase : rowErase next row col last = true
        · rw [paintCols_erase tables prev next row last pen col hge hskip' herase]
          exact erase_ops_safe pen row col
        · have herase' : rowErase next row col last = false := by
            cases he : rowErase next row col last <;> simp_all
          rw [paintCols_paint tables prev next row last pen col hge hskip' herase']
          obtain ⟨mid, hmid⟩ := rowPaint_extends tables pen next row col
          obtain ⟨extra, hextra⟩ :=
            paintCols_extends tables prev next row last (last - (col + 1))
              (rowPaint tables pen next row col) (col + 1) rfl
          have hdrop :
              (paintCols tables prev next row last (rowPaint tables pen next row col)
                  (col + 1)).ops.drop pen.ops.length =
                mid ++ extra := by
            rw [hextra, hmid]
            simp [List.append_assoc]
          have hmidS := rowPaint_ops_safe tables pen next row col
          have hmidEq : mid = (rowPaint tables pen next row col).ops.drop pen.ops.length := by
            rw [hmid]
            simp
          have hextraS := ih (rowPaint tables pen next row col) (col + 1) (by omega)
          have hextraEq :
              extra =
                (paintCols tables prev next row last (rowPaint tables pen next row col)
                    (col + 1)).ops.drop (rowPaint tables pen next row col).ops.length := by
            rw [hextra]
            simp
          rw [hdrop]
          refine ⟨?_, ?_, ?_⟩
          · exact all_append _ _ (by simpa [hmidEq] using hmidS.1)
              (by simpa [hextraEq] using hextraS.1)
          · exact all_append _ _ (by simpa [hmidEq] using hmidS.2.1)
              (by simpa [hextraEq] using hextraS.2.1)
          · exact not_mem_append _ _ (by simpa [hmidEq] using hmidS.2.2)
              (by simpa [hextraEq] using hextraS.2.2)

theorem frameRows_ops_safe (tables : Tables) (prev next : Grid) (pen : Pen) :
    let ops := (frameRows tables pen prev next).ops.drop pen.ops.length
    ops.all keepsRegion = true ∧ ops.all keepsVisible = true ∧ Op.clear ∉ ops := by
  have hwalk : ∀ n pen row, next.size.rows - row = n →
      let ops := (frameRows.walk tables prev next pen row).ops.drop pen.ops.length
      ops.all keepsRegion = true ∧ ops.all keepsVisible = true ∧ Op.clear ∉ ops := by
    intro n
    induction n with
    | zero =>
      intro pen row hnlen
      have hge : row ≥ next.size.rows := by omega
      simp [frameRows_walk_ge tables prev next pen row hge]
    | succ n ih =>
      intro pen row hnlen
      by_cases hge : row ≥ next.size.rows
      · simp [frameRows_walk_ge tables prev next pen row hge]
      · rw [frameRows_walk_step tables prev next pen row hge]
        let last := rowLast prev next row
        let painted := paintCols tables prev next row last pen 0
        obtain ⟨mid, hmid⟩ :=
          paintCols_extends tables prev next row last (last - 0) pen 0 rfl
        obtain ⟨extra, hextra⟩ :=
          frameRows_walk_extends tables prev next (next.size.rows - (row + 1)) painted (row + 1)
            rfl
        have hdrop :
            (frameRows.walk tables prev next painted (row + 1)).ops.drop pen.ops.length =
              mid ++ extra := by
          rw [hextra, hmid]
          simp [List.append_assoc]
        have hmidS := paintCols_ops_safe tables prev next row last (last - 0) pen 0 rfl
        have hmidEq : mid = painted.ops.drop pen.ops.length := by
          rw [hmid]
          simp
        have hextraS := ih painted (row + 1) (by omega)
        have hextraEq :
            extra =
              (frameRows.walk tables prev next painted (row + 1)).ops.drop painted.ops.length := by
          rw [hextra]
          simp
        rw [hdrop]
        refine ⟨?_, ?_, ?_⟩
        · exact all_append _ _ (by simpa [hmidEq] using hmidS.1)
            (by simpa [hextraEq] using hextraS.1)
        · exact all_append _ _ (by simpa [hmidEq] using hmidS.2.1)
            (by simpa [hextraEq] using hextraS.2.1)
        · exact not_mem_append _ _ (by simpa [hmidEq] using hmidS.2.2)
            (by simpa [hextraEq] using hextraS.2.2)
  exact hwalk (next.size.rows - 0) pen 0 rfl

theorem paintCols_visible (tables : Tables) (prev next : Grid) (row last : Nat) :
    ∀ n pen col, last - col = n →
      (paintCols tables prev next row last pen col).visible = pen.visible := by
  intro n
  induction n with
  | zero =>
    intro pen col hnlen
    have hge : col ≥ last := by omega
    simp [paintCols_ge tables prev next row last pen col hge]
  | succ n ih =>
    intro pen col hnlen
    by_cases hge : col ≥ last
    · simp [paintCols_ge tables prev next row last pen col hge]
    · by_cases hskip : rowSkip prev next row col = true
      · rw [paintCols_skip tables prev next row last pen col hge hskip]
        exact ih pen (col + 1) (by omega)
      · have hskip' : rowSkip prev next row col = false := by
          cases hs : rowSkip prev next row col <;> simp_all
        by_cases herase : rowErase next row col last = true
        · rw [paintCols_erase tables prev next row last pen col hge hskip' herase]
          simp [emitOps, setPen, moveTo]
        · have herase' : rowErase next row col last = false := by
            cases he : rowErase next row col last <;> simp_all
          rw [paintCols_paint tables prev next row last pen col hge hskip' herase']
          have := ih (rowPaint tables pen next row col) (col + 1) (by omega)
          simpa [rowPaint, emitOps, setPen, moveTo] using this

theorem frameRows_visible (tables : Tables) (pen : Pen) (prev next : Grid) :
    (frameRows tables pen prev next).visible = pen.visible := by
  have hwalk : ∀ n pen row, next.size.rows - row = n →
      (frameRows.walk tables prev next pen row).visible = pen.visible := by
    intro n
    induction n with
    | zero =>
      intro pen row hnlen
      have hge : row ≥ next.size.rows := by omega
      simp [frameRows_walk_ge tables prev next pen row hge]
    | succ n ih =>
      intro pen row hnlen
      by_cases hge : row ≥ next.size.rows
      · simp [frameRows_walk_ge tables prev next pen row hge]
      · rw [frameRows_walk_step tables prev next pen row hge]
        have := ih (paintCols tables prev next row (rowLast prev next row) pen 0) (row + 1)
          (by omega)
        simpa [paintCols_visible tables prev next row (rowLast prev next row)
          (rowLast prev next row - 0) pen 0 rfl] using this
  exact hwalk (next.size.rows - 0) pen 0 rfl

theorem Shows_grid (t : Term) (grid : Grid) (cursor : Cursor)
    (h : t.Shows grid cursor = true) : t.grid = grid := by
  have hs := Shows_size t grid cursor h
  have hc := Shows_cells t grid cursor h
  cases hg : t.grid
  cases grid
  simp_all

theorem blankPen_ops (visible : Bool) : (blankPen visible).ops = [] := rfl
theorem blankPen_style (visible : Bool) : (blankPen visible).style = defaultStyle := rfl
theorem blankPen_pos (visible : Bool) : (blankPen visible).pos = .arbitrary 0 := rfl
theorem blankPen_visible (visible : Bool) : (blankPen visible).visible = visible := rfl

theorem framePenReset_ops (pen : Pen) :
    (framePenReset pen).ops = pen.ops ∨ (framePenReset pen).ops = pen.ops ++ [.sgrReset] := by
  unfold framePenReset setPen styleTransition
  by_cases he : (pen.style == defaultStyle) = true
  · simp [he]
  · have hne : pen.style ≠ defaultStyle := by
      intro h
      simp [h] at he
    simp [hne]

theorem framePenReset_style (pen : Pen) : (framePenReset pen).style = defaultStyle := by
  simp [framePenReset, setPen]

theorem framePenReset_pos (pen : Pen) : (framePenReset pen).pos = pen.pos := by
  simp [framePenReset, setPen]

theorem framePenReset_visible (pen : Pen) : (framePenReset pen).visible = pen.visible := by
  simp [framePenReset, setPen]

theorem frameCursor_visible (pen : Pen) (cur' : Cursor) :
    (frameCursor pen cur').visible = cur'.visible := by
  unfold frameCursor
  split
  · rename_i hv
    dsimp [moveTo]
    split
    · rename_i hp
      simp [hp, hv]
    · simp [hv]
  · rename_i hv
    split
    · simp [hv]
    · rename_i hp
      cases h : cur'.visible <;> simp_all

theorem frameSyncEnd_ops (pen : Pen) (caps : Caps) :
    (frameSyncEnd pen caps).ops = pen.ops ∨
      (frameSyncEnd pen caps).ops = pen.ops ++ [.endSync] := by
  unfold frameSyncEnd
  split
  · exact Or.inr (by simp [emitOps])
  · exact Or.inl rfl

theorem frameSyncEnd_style (pen : Pen) (caps : Caps) :
    (frameSyncEnd pen caps).style = pen.style := by
  unfold frameSyncEnd
  split <;> simp [emitOps]

theorem frameSyncEnd_pos (pen : Pen) (caps : Caps) :
    (frameSyncEnd pen caps).pos = pen.pos := by
  unfold frameSyncEnd
  split <;> simp [emitOps]

theorem frameSyncEnd_visible (pen : Pen) (caps : Caps) :
    (frameSyncEnd pen caps).visible = pen.visible := by
  unfold frameSyncEnd
  split <;> simp [emitOps]

theorem run_syncEnd (adv : Adversary) (t : Term) (pen : Pen) (caps : Caps) :
    let pen' := frameSyncEnd pen caps
    let t' := Term.run adv t (pen'.ops.drop pen.ops.length)
    t'.grid = t.grid ∧
      t'.pen = t.pen ∧
      t'.pos = t.pos ∧
      t'.region = t.region ∧
      t'.visible = t.visible ∧
      t'.tables = t.tables := by
  unfold frameSyncEnd
  split
  · simp [emitOps, run_endSync, clearPending]
  · simp [Term.run]

theorem run_show_fields (adv : Adversary) (t : Term) :
    (Term.run adv t [.showCursor]).grid = t.grid ∧
      (Term.run adv t [.showCursor]).pen = t.pen ∧
      (Term.run adv t [.showCursor]).pos = t.pos ∧
      (Term.run adv t [.showCursor]).region = t.region ∧
      (Term.run adv t [.showCursor]).visible = true ∧
      (Term.run adv t [.showCursor]).tables = t.tables := by
  simp [run_show, clearPending]

theorem run_hide_fields (adv : Adversary) (t : Term) :
    (Term.run adv t [.hideCursor]).grid = t.grid ∧
      (Term.run adv t [.hideCursor]).pen = t.pen ∧
      (Term.run adv t [.hideCursor]).pos = t.pos ∧
      (Term.run adv t [.hideCursor]).region = t.region ∧
      (Term.run adv t [.hideCursor]).visible = false ∧
      (Term.run adv t [.hideCursor]).tables = t.tables := by
  simp [run_hide, clearPending]

theorem run_frameCursor (adv : Adversary) (t : Term) (pen : Pen) (cur' : Cursor)
    (hpos : PosAgrees t.pos pen.pos)
    (hvis : t.visible = pen.visible)
    (hbound : cur'.visible = true →
      cur'.row < t.grid.size.rows ∧ cur'.col < t.grid.size.cols) :
    (Term.run adv t ((frameCursor pen cur').ops.drop pen.ops.length)).grid = t.grid ∧
      (Term.run adv t ((frameCursor pen cur').ops.drop pen.ops.length)).pen = t.pen ∧
      (Term.run adv t ((frameCursor pen cur').ops.drop pen.ops.length)).region = t.region ∧
      (Term.run adv t ((frameCursor pen cur').ops.drop pen.ops.length)).tables = t.tables ∧
      (Term.run adv t ((frameCursor pen cur').ops.drop pen.ops.length)).visible = cur'.visible ∧
      (cur'.visible = true →
        (Term.run adv t ((frameCursor pen cur').ops.drop pen.ops.length)).pos =
          .known cur'.row cur'.col) ∧
      (frameCursor pen cur').visible = cur'.visible ∧
      (frameCursor pen cur').style = pen.style ∧
      PosAgrees (Term.run adv t ((frameCursor pen cur').ops.drop pen.ops.length)).pos
        (frameCursor pen cur').pos := by
  unfold frameCursor
  split
  · rename_i hv
    have hb := hbound hv
    have hmove := run_moveTo adv t pen cur'.row cur'.col hpos hb.1 hb.2
    dsimp [moveTo]
    split
    · rename_i hp
      have hdrop :
          (pen.ops ++ motion pen.pos cur'.row cur'.col).drop pen.ops.length =
            motion pen.pos cur'.row cur'.col := by
        simp
      rw [hdrop]
      refine And.intro hmove.1 ?_
      refine And.intro hmove.2.1 ?_
      refine And.intro hmove.2.2.2.1 ?_
      refine And.intro hmove.2.2.2.2.2 ?_
      refine And.intro ?_ ?_
      · rw [hmove.2.2.2.2.1, hvis, hp]
        exact hv.symm
      refine And.intro ?_ ?_
      · intro _
        exact hmove.2.2.1
      refine And.intro ?_ ?_
      · simp [hp, hv]
      refine And.intro ?_ ?_
      · simp
      exact Or.inl (by simp [hmove.2.2.1])
    · rename_i hp
      have hdrop :
          ({ emitOps
              { pen with
                ops := pen.ops ++ motion pen.pos cur'.row cur'.col
                pos := .known cur'.row cur'.col }
              [Op.showCursor] with visible := true }).ops.drop pen.ops.length =
            motion pen.pos cur'.row cur'.col ++ [Op.showCursor] := by
        simp [emitOps, List.append_assoc]
      rw [hdrop, run_append]
      let t1 := Term.run adv t (motion pen.pos cur'.row cur'.col)
      have ht1 : t1.grid = t.grid ∧ t1.pen = t.pen ∧ t1.pos = .known cur'.row cur'.col ∧
          t1.region = t.region ∧ t1.visible = t.visible ∧ t1.tables = t.tables := hmove
      have hshow := run_show_fields adv t1
      refine And.intro ?_ ?_
      · rw [hshow.1, ht1.1]
      refine And.intro ?_ ?_
      · rw [hshow.2.1, ht1.2.1]
      refine And.intro ?_ ?_
      · rw [hshow.2.2.2.1, ht1.2.2.2.1]
      refine And.intro ?_ ?_
      · rw [hshow.2.2.2.2.2, ht1.2.2.2.2.2]
      refine And.intro ?_ ?_
      · rw [hshow.2.2.2.2.1]
        exact hv.symm
      refine And.intro ?_ ?_
      · intro _
        rw [hshow.2.2.1, ht1.2.2.1]
      refine And.intro ?_ ?_
      · simp [hv]
      refine And.intro ?_ ?_
      · simp [emitOps]
      exact Or.inl (by rw [hshow.2.2.1, ht1.2.2.1]; simp [emitOps])
  · rename_i hv
    split
    · rename_i hp
      have hdrop :
          ({ emitOps pen [.hideCursor] with visible := false }).ops.drop pen.ops.length =
            [.hideCursor] := by
        simp [emitOps]
      rw [hdrop]
      have hhide := run_hide_fields adv t
      refine And.intro hhide.1 ?_
      refine And.intro hhide.2.1 ?_
      refine And.intro hhide.2.2.2.1 ?_
      refine And.intro hhide.2.2.2.2.2 ?_
      refine And.intro ?_ ?_
      · simp [hhide.2.2.2.2.1, hv]
      refine And.intro ?_ ?_
      · intro htrue
        simp [hv] at htrue
      refine And.intro ?_ ?_
      · simp [hv]
      refine And.intro ?_ ?_
      · simp [emitOps]
      simpa [hhide.2.2.1, emitOps] using hpos
    · have hdrop : pen.ops.drop pen.ops.length = [] := by simp
      rw [hdrop]
      refine And.intro rfl ?_
      refine And.intro rfl ?_
      refine And.intro rfl ?_
      refine And.intro rfl ?_
      refine And.intro ?_ ?_
      · have hp : pen.visible = false := by
          cases hpv : pen.visible <;> simp_all
        have hc : cur'.visible = false := by
          cases hcv : cur'.visible <;> simp_all
        simp [Term.run, hvis, hp, hc]
      refine And.intro ?_ ?_
      · intro htrue
        simp [hv] at htrue
      refine And.intro ?_ ?_
      · cases hc : cur'.visible <;> simp_all
      refine And.intro rfl ?_
      exact hpos

theorem hideOrSync_producible (pen : Pen) (caps : Caps) :
    producible ((frameHideOrSync pen caps).ops.drop pen.ops.length) = true := by
  cases hops : frameHideOrSync_ops pen caps with
  | inl h => simp [h, producible]
  | inr h =>
    cases h with
    | inl hsync => simp [hsync, beginSync_producible]
    | inr hhide => simp [hhide, hide_producible]

theorem hideOrSync_no_clear (pen : Pen) (caps : Caps) :
    Op.clear ∉ (frameHideOrSync pen caps).ops.drop pen.ops.length := by
  cases hops : frameHideOrSync_ops pen caps with
  | inl h => simp [h]
  | inr h =>
    cases h with
    | inl hsync => simp [hsync]
    | inr hhide => simp [hhide]

theorem scroll_no_clear (hint : Scroll) :
    Op.clear ∉ [.setScrollRegion hint.top hint.bottom, .scrollUp hint.n, .resetScrollRegion] := by
  simp

theorem penReset_producible (pen : Pen) :
    producible ((framePenReset pen).ops.drop pen.ops.length) = true := by
  cases hops : framePenReset_ops pen with
  | inl h => simp [h, producible]
  | inr h => simp [h, sgrReset_producible]

theorem penReset_no_clear (pen : Pen) :
    Op.clear ∉ (framePenReset pen).ops.drop pen.ops.length := by
  cases hops : framePenReset_ops pen with
  | inl h => simp [h]
  | inr h => simp [h]

theorem frameCursor_style (pen : Pen) (cur' : Cursor) :
    (frameCursor pen cur').style = pen.style := by
  unfold frameCursor
  split
  · dsimp [moveTo]
    split <;> simp [emitOps]
  · split <;> simp [emitOps]

theorem frameCursor_producible (pen : Pen) (cur' : Cursor) :
    producible ((frameCursor pen cur').ops.drop pen.ops.length) = true := by
  unfold frameCursor
  split
  · dsimp [moveTo]
    split
    · simp [motion_producible]
    · simp [emitOps, producible_append, motion_producible, show_producible]
  · split
    · simp [emitOps, hide_producible]
    · simp [producible]

theorem frameCursor_no_clear (pen : Pen) (cur' : Cursor) :
    Op.clear ∉ (frameCursor pen cur').ops.drop pen.ops.length := by
  unfold frameCursor
  split
  · dsimp [moveTo]
    split
    · simp [motion_no_clear]
    · simp [emitOps, List.mem_append, motion_no_clear]
  · split
    · simp [emitOps]
    · simp

theorem syncEnd_producible (pen : Pen) (caps : Caps) :
    producible ((frameSyncEnd pen caps).ops.drop pen.ops.length) = true := by
  cases hops : frameSyncEnd_ops pen caps with
  | inl h => simp [h, producible]
  | inr h => simp [h, endSync_producible]

theorem syncEnd_no_clear (pen : Pen) (caps : Caps) :
    Op.clear ∉ (frameSyncEnd pen caps).ops.drop pen.ops.length := by
  cases hops : frameSyncEnd_ops pen caps with
  | inl h => simp [h]
  | inr h => simp [h]

theorem size_ne_false (a b : Size) (h : a = b) : (a != b) = false := by
  simp [h]

theorem grid_eq_of_beq (a b : Grid) (h : (a == b) = true) : a = b :=
  eq_of_beq h

theorem cursor_eq_of_beq (a b : Cursor) (h : (a == b) = true) : a = b :=
  eq_of_beq h

theorem Shows_same (t : Term) (prev next : Grid) (cur cur' : Cursor)
    (ht : t.Shows prev cur = true) (hg : prev = next) (hc : cur = cur') :
    t.Shows next cur' = true := by
  rw [← hg, ← hc]
  exact ht

theorem scrolledGrid_size (grid : Grid) (hint : Scroll) :
    (scrolledGrid grid hint).size = grid.size :=
  scrollGrid_size grid { top := hint.top, bottom := hint.bottom } hint.n

theorem wf_rows_pos (tables : Tables) (grid : Grid) (h : Grid.wf tables grid = true) :
    grid.size.rows ≥ 1 :=
  (wf_unpack tables grid h).1

theorem wf_cols_pos (tables : Tables) (grid : Grid) (h : Grid.wf tables grid = true) :
    grid.size.cols ≥ 1 :=
  (wf_unpack tables grid h).2.1

theorem blankPen_arbitrary (visible : Bool) :
    ∃ r, (blankPen visible).pos = .arbitrary r :=
  ⟨0, rfl⟩

theorem hideOrSync_extends (pen : Pen) (caps : Caps) :
    (frameHideOrSync pen caps).ops =
      pen.ops ++ (frameHideOrSync pen caps).ops.drop pen.ops.length := by
  cases hops : frameHideOrSync_ops pen caps with
  | inl h => simp [h]
  | inr h =>
    cases h with
    | inl hsync => simp [hsync]
    | inr hhide => simp [hhide]

theorem frameScroll_extends (pen : Pen) (prev : Grid) (hint : Option Scroll) :
    (frameScroll pen prev hint).1.ops =
      pen.ops ++ (frameScroll pen prev hint).1.ops.drop pen.ops.length := by
  cases hops : frameScroll_ops pen prev hint with
  | inl hidle => simp [hidle]
  | inr hsc =>
    obtain ⟨h, _, _, hops'⟩ := hsc
    simp [hops']

theorem frameRows_extends (tables : Tables) (prev next : Grid) (pen : Pen) :
    (frameRows tables pen prev next).ops =
      pen.ops ++ (frameRows tables pen prev next).ops.drop pen.ops.length := by
  obtain ⟨extra, hextra⟩ :=
    frameRows_walk_extends tables prev next (next.size.rows - 0) pen 0 rfl
  have hops : (frameRows tables pen prev next).ops = pen.ops ++ extra := by
    simpa [frameRows] using hextra
  rw [hops]
  simp

theorem framePenReset_extends (pen : Pen) :
    (framePenReset pen).ops = pen.ops ++ (framePenReset pen).ops.drop pen.ops.length := by
  cases hops : framePenReset_ops pen with
  | inl h => simp [h]
  | inr h => simp [h]

theorem frameCursor_extends (pen : Pen) (cur' : Cursor) :
    (frameCursor pen cur').ops = pen.ops ++ (frameCursor pen cur').ops.drop pen.ops.length := by
  unfold frameCursor
  split
  · dsimp [moveTo]
    split
    · simp
    · simp [emitOps, List.append_assoc]
  · split
    · simp [emitOps]
    · simp

theorem frameSyncEnd_extends (pen : Pen) (caps : Caps) :
    (frameSyncEnd pen caps).ops =
      pen.ops ++ (frameSyncEnd pen caps).ops.drop pen.ops.length := by
  cases hops : frameSyncEnd_ops pen caps with
  | inl h => simp [h]
  | inr h => simp [h]

theorem frameScroll_drop_no_clear (pen : Pen) (prev : Grid) (hint : Option Scroll) :
    Op.clear ∉ (frameScroll pen prev hint).1.ops.drop pen.ops.length := by
  cases hops : frameScroll_ops pen prev hint with
  | inl hidle => simp [hidle]
  | inr hsc =>
    obtain ⟨h, _, _, hops'⟩ := hsc
    have hdrop :
        (frameScroll pen prev hint).1.ops.drop pen.ops.length =
          [.setScrollRegion h.top h.bottom, .scrollUp h.n, .resetScrollRegion] := by
      simp [hops']
    rw [hdrop]
    exact scroll_no_clear h

theorem frameScroll_drop_producible (pen : Pen) (prev : Grid) (hint : Option Scroll) :
    producible ((frameScroll pen prev hint).1.ops.drop pen.ops.length) = true := by
  cases hops : frameScroll_ops pen prev hint with
  | inl hidle => simp [hidle, producible]
  | inr hsc =>
    obtain ⟨h, _, hv, hops'⟩ := hsc
    have hdrop :
        (frameScroll pen prev hint).1.ops.drop pen.ops.length =
          [.setScrollRegion h.top h.bottom, .scrollUp h.n, .resetScrollRegion] := by
      simp [hops']
    rw [hdrop]
    exact scroll_producible prev.size h hv

theorem frameScroll_idle_grid (pen : Pen) (prev : Grid) (hint : Option Scroll)
    (h : (frameScroll pen prev hint).1.ops = pen.ops) :
    (frameScroll pen prev hint).2 = prev := by
  match hint with
  | none => simp [frameScroll]
  | some s =>
    by_cases hv : scrollValid prev.size s = true
    · simp [frameScroll, hv, emitOps] at h
    · have hv' : scrollValid prev.size s = false := by
        cases hs : scrollValid prev.size s <;> simp_all
      simp [frameScroll, hv']

theorem frameScroll_prev2_wf (tables : Tables) (pen : Pen) (prev : Grid)
    (hint : Option Scroll) (hp : Grid.wf tables prev = true) :
    Grid.wf tables (frameScroll pen prev hint).2 = true := by
  cases hops : frameScroll_ops pen prev hint with
  | inl hidle =>
    rw [frameScroll_idle_grid pen prev hint hidle]
    exact hp
  | inr hsc =>
    obtain ⟨h, hh, hv, _⟩ := hsc
    have hgrid : (frameScroll pen prev hint).2 = scrolledGrid prev h := by
      simp [frameScroll, hh, hv]
    rw [hgrid]
    exact scrollGrid_wf tables prev h hp hv

theorem frameScroll_prev2_size (pen : Pen) (prev next : Grid) (hint : Option Scroll)
    (hs : prev.size = next.size) :
    (frameScroll pen prev hint).2.size = next.size := by
  cases hops : frameScroll_ops pen prev hint with
  | inl hidle =>
    rw [frameScroll_idle_grid pen prev hint hidle, hs]
  | inr hsc =>
    obtain ⟨h, hh, hv, _⟩ := hsc
    have hgrid : (frameScroll pen prev hint).2 = scrolledGrid prev h := by
      simp [frameScroll, hh, hv]
    rw [hgrid, scrolledGrid_size, hs]

theorem afterHide_arbitrary (visible : Bool) (caps : Caps) :
    (frameHideOrSync (blankPen visible) caps).pos = .arbitrary 0 := by
  rw [frameHideOrSync_pos, blankPen_pos]

theorem afterScroll_arbitrary (visible : Bool) (caps : Caps) (prev : Grid)
    (hint : Option Scroll) :
    ∃ r, (frameScroll (frameHideOrSync (blankPen visible) caps) prev hint).1.pos =
      .arbitrary r := by
  cases hp : frameScroll_pos (frameHideOrSync (blankPen visible) caps) prev hint with
  | inl heq => exact ⟨0, heq.trans (afterHide_arbitrary visible caps)⟩
  | inr heq => exact ⟨0, heq⟩

theorem run_extends (adv : Adversary) (t : Term) (before after : List Op)
    (h : after = before ++ after.drop before.length) :
    Term.run adv t after =
      Term.run adv (Term.run adv t before) (after.drop before.length) := by
  conv => lhs; rw [h]
  exact run_append adv t before (after.drop before.length)

theorem frame_ops_concat (pen0 pen1 pen2 pen3 pen4 pen5 pen6 : Pen)
    (h0 : pen0.ops = [])
    (e1 : pen1.ops = pen0.ops ++ pen1.ops.drop pen0.ops.length)
    (e2 : pen2.ops = pen1.ops ++ pen2.ops.drop pen1.ops.length)
    (e3 : pen3.ops = pen2.ops ++ pen3.ops.drop pen2.ops.length)
    (e4 : pen4.ops = pen3.ops ++ pen4.ops.drop pen3.ops.length)
    (e5 : pen5.ops = pen4.ops ++ pen5.ops.drop pen4.ops.length)
    (e6 : pen6.ops = pen5.ops ++ pen6.ops.drop pen5.ops.length) :
    pen6.ops =
      pen1.ops.drop pen0.ops.length ++
        pen2.ops.drop pen1.ops.length ++
        pen3.ops.drop pen2.ops.length ++
        pen4.ops.drop pen3.ops.length ++
        pen5.ops.drop pen4.ops.length ++
        pen6.ops.drop pen5.ops.length := by
  let d1 := pen1.ops.drop pen0.ops.length
  let d2 := pen2.ops.drop pen1.ops.length
  let d3 := pen3.ops.drop pen2.ops.length
  let d4 := pen4.ops.drop pen3.ops.length
  let d5 := pen5.ops.drop pen4.ops.length
  let d6 := pen6.ops.drop pen5.ops.length
  calc
    pen6.ops = pen5.ops ++ d6 := e6
    _ = pen4.ops ++ d5 ++ d6 := by
      rw [e5]
    _ = pen3.ops ++ d4 ++ d5 ++ d6 := by
      rw [e4]
    _ = pen2.ops ++ d3 ++ d4 ++ d5 ++ d6 := by
      rw [e3]
    _ = pen1.ops ++ d2 ++ d3 ++ d4 ++ d5 ++ d6 := by
      rw [e2]
    _ = pen0.ops ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ d6 := by
      rw [e1]
    _ = d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ d6 := by
      rw [h0]
      simp

theorem diff_no_clear (tables : Tables) (prev next : Grid) (cur cur' : Cursor)
    (hint : Option Scroll) (caps : Caps)
    (hs : prev.size = next.size) :
    Op.clear ∉ emitOpsOf tables prev next cur cur' hint caps false := by
  unfold emitOpsOf
  split
  · simp
  · have hfresh : (false || prev.size != next.size) = false := by
      simp [size_ne_false prev.size next.size hs]
    simp [hfresh, frameFresh]
    let pen0 := blankPen cur.visible
    let pen1 := frameHideOrSync pen0 caps
    let scrolled := frameScroll pen1 prev hint
    let pen2 := scrolled.1
    let prev2 := scrolled.2
    let pen3 := frameRows tables pen2 prev2 next
    let pen4 := framePenReset pen3
    let pen5 := frameCursor pen4 cur'
    let pen6 := frameSyncEnd pen5 caps
    have hall :=
      frame_ops_concat pen0 pen1 pen2 pen3 pen4 pen5 pen6 rfl
        (hideOrSync_extends pen0 caps)
        (frameScroll_extends pen1 prev hint)
        (frameRows_extends tables prev2 next pen2)
        (framePenReset_extends pen3)
        (frameCursor_extends pen4 cur')
        (frameSyncEnd_extends pen5 caps)
    change Op.clear ∉ pen6.ops
    rw [hall]
    exact not_mem_append _ _
      (not_mem_append _ _
        (not_mem_append _ _
          (not_mem_append _ _
            (not_mem_append _ _
              (hideOrSync_no_clear pen0 caps)
              (frameScroll_drop_no_clear pen1 prev hint))
            (frameRows_ops_safe tables prev2 next pen2).2.2)
          (penReset_no_clear pen3))
        (frameCursor_no_clear pen4 cur'))
      (syncEnd_no_clear pen5 caps)

theorem diff_sound (adv : Adversary) (tables : Tables) (prev next : Grid)
    (cur cur' : Cursor) (hint : Option Scroll) (caps : Caps)
    (hp : WF tables prev) (hn : WF tables next) (hs : prev.size = next.size)
    (hcanon : stylesCanonical tables = true)
    (hcanonC : clustersCanonical tables = true)
    (hstyles : stylesOk tables = true)
    (hcur : cur'.visible = true →
      cur'.row < next.size.rows ∧ cur'.col < next.size.cols)
    (t : Term) (ht : t.Shows prev cur = true) (htables : t.tables = tables) :
    ∃ ops,
      decode (emit tables prev next cur cur' hint caps false) = some ops ∧
        (Term.run adv t ops).Shows next cur' = true := by
  let ops := emitOpsOf tables prev next cur cur' hint caps false
  have hprod : producible ops = true := by
    unfold ops emitOpsOf
    split
    · simp [producible]
    · have hfresh : (false || prev.size != next.size) = false := by
        simp [size_ne_false prev.size next.size hs]
      simp [hfresh, frameFresh]
      let pen0 := blankPen cur.visible
      let pen1 := frameHideOrSync pen0 caps
      let scrolled := frameScroll pen1 prev hint
      let pen2 := scrolled.1
      let prev2 := scrolled.2
      let pen3 := frameRows tables pen2 prev2 next
      let pen4 := framePenReset pen3
      let pen5 := frameCursor pen4 cur'
      let pen6 := frameSyncEnd pen5 caps
      have hstyle2 : styleOk pen2.style = true := by
        rw [show pen2.style = pen1.style from frameScroll_style pen1 prev hint]
        rw [show pen1.style = pen0.style from frameHideOrSync_style pen0 caps]
        rw [blankPen_style]
        exact styleOk_default
      have hall :=
        frame_ops_concat pen0 pen1 pen2 pen3 pen4 pen5 pen6 rfl
          (hideOrSync_extends pen0 caps)
          (frameScroll_extends pen1 prev hint)
          (frameRows_extends tables prev2 next pen2)
          (framePenReset_extends pen3)
          (frameCursor_extends pen4 cur')
          (frameSyncEnd_extends pen5 caps)
      change producible pen6.ops = true
      rw [hall]
      exact producible_append _ _
        (producible_append _ _
          (producible_append _ _
            (producible_append _ _
              (producible_append _ _
                (hideOrSync_producible pen0 caps)
                (frameScroll_drop_producible pen1 prev hint))
              (frameRows_producible tables prev2 next pen2 hn hstyles hstyle2))
            (penReset_producible pen3))
          (frameCursor_producible pen4 cur'))
        (syncEnd_producible pen5 caps)
  refine ⟨ops, ?_, ?_⟩
  · simpa [emit, ops] using decode_encode ops hprod
  · unfold ops emitOpsOf
    split
    · rename_i hunch
      simp [Term.run]
      simp [frameUnchanged] at hunch
      exact Shows_same t prev next cur cur' ht hunch.1 hunch.2
    · have hfresh : (false || prev.size != next.size) = false := by
        simp [size_ne_false prev.size next.size hs]
      simp [hfresh, frameFresh]
      let pen0 := blankPen cur.visible
      let pen1 := frameHideOrSync pen0 caps
      let t1 := Term.run adv t pen1.ops
      have hpen0 : t.pen = pen0.style := by
        rw [blankPen_style]
        exact Shows_pen t prev cur ht
      have hvis0 : t.visible = pen0.visible := by
        rw [blankPen_visible]
        exact Shows_visible t prev cur ht
      have hhide := run_hideOrSync adv t pen0 caps hpen0 hvis0
      have ht1 : t1.grid = t.grid ∧ t1.pen = t.pen ∧ t1.pos = t.pos ∧ t1.region = t.region ∧
          t1.tables = t.tables ∧ t1.visible = pen1.visible ∧
          (pen1.ops = pen0.ops ∨ t1.pending = []) := by
        simpa [t1, pen1, pen0, blankPen] using hhide
      let scrolled := frameScroll pen1 prev hint
      let pen2 := scrolled.1
      let prev2 := scrolled.2
      let t2 := Term.run adv t1 (pen2.ops.drop pen1.ops.length)
      have hscroll :
          t2.grid = prev2 ∧
            t2.pen = t1.pen ∧
            t2.region = fullRegion t2.grid.size.rows ∧
            t2.visible = t1.visible ∧
            t2.tables = t1.tables ∧
            pen2.style = pen1.style ∧
            pen2.visible = pen1.visible ∧
            (∃ r, pen2.pos = .arbitrary r) := by
        cases hsops : frameScroll_ops pen1 prev hint with
        | inl hidle =>
          have hprev2 : prev2 = prev := frameScroll_idle_grid pen1 prev hint hidle
          have ht2 : t2 = t1 := by
            have hdrop : pen2.ops.drop pen1.ops.length = [] := by
              simp [pen2, scrolled, hidle]
            simp [t2, hdrop, Term.run]
          refine ⟨?_, ?_, ?_, ?_, ?_, frameScroll_style pen1 prev hint,
            frameScroll_visible pen1 prev hint, afterScroll_arbitrary cur.visible caps prev hint⟩
          · rw [ht2, ht1.1, Shows_grid t prev cur ht, hprev2]
          · rw [ht2]
          · rw [ht2, ht1.2.2.2.1, Shows_region t prev cur ht, ht1.1,
              Shows_size t prev cur ht, hs]
          · rw [ht2]
          · rw [ht2]
        | inr hsc =>
          obtain ⟨h, hh, hv, hops⟩ := hsc
          have hdrop : pen2.ops.drop pen1.ops.length =
              [.setScrollRegion h.top h.bottom, .scrollUp h.n, .resetScrollRegion] := by
            simp [pen2, scrolled, hops]
          have hrun :=
            run_scroll adv t1 h
              (by
                rw [ht1.1, Shows_size t prev cur ht]
                exact hv)
              (by
                rw [ht1.2.2.2.1, Shows_region t prev cur ht, ht1.1])
          have ht2s : t2.grid = scrolledGrid t1.grid h ∧ t2.pen = t1.pen ∧
              t2.pos = .arbitrary 0 ∧ t2.region = fullRegion t1.grid.size.rows ∧
              t2.visible = t1.visible ∧ t2.tables = t1.tables ∧ t2.pending = [] ∧
              t2.grid.size = t1.grid.size := by
            simpa [t2, hdrop] using hrun
          have hprev2 : prev2 = scrolledGrid prev h := by
            simp [prev2, scrolled, frameScroll, hh, hv]
          refine ⟨?_, ht2s.2.1, ?_, ht2s.2.2.2.2.1, ht2s.2.2.2.2.2.1,
            frameScroll_style pen1 prev hint, frameScroll_visible pen1 prev hint,
            afterScroll_arbitrary cur.visible caps prev hint⟩
          · rw [ht2s.1, ht1.1, Shows_grid t prev cur ht, hprev2]
          · rw [ht2s.2.2.2.1, ht2s.2.2.2.2.2.2.2]
      let pen3 := frameRows tables pen2 prev2 next
      let t3 := Term.run adv t2 (pen3.ops.drop pen2.ops.length)
      have hp2 : Grid.wf tables prev2 = true :=
        frameScroll_prev2_wf tables pen1 prev hint hp
      have hsize2 : prev2.size = next.size :=
        frameScroll_prev2_size pen1 prev next hint hs
      have hrows :=
        frameRows_sound adv tables prev2 next t2 pen2 hp2 hn hcanon hcanonC hstyles hsize2
          (by
            rw [hscroll.1, hsize2])
          (by
            rw [hscroll.2.1, ht1.2.1, Shows_pen t prev cur ht, hscroll.2.2.2.2.2.1,
              frameHideOrSync_style, blankPen_style])
          (Or.inr hscroll.2.2.2.2.2.2.2)
          (by
            rw [hscroll.2.1, ht1.2.1, Shows_pen t prev cur ht]
            exact styleOk_default)
          (by
            rw [hscroll.2.2.2.2.1, ht1.2.2.2.2.1, htables]
            exact tablesPrefix_self tables)
          (by
            rw [hscroll.1])
          (Or.inr (afterScroll_arbitrary cur.visible caps prev hint))
      obtain ⟨hcells3, hpen3, hpos3, hok3, _hpref3, hsize3⟩ := hrows
      have hsafe3 := frameRows_ops_safe tables prev2 next pen2
      have hregion3 : t3.region = t2.region :=
        run_region adv t2 (pen3.ops.drop pen2.ops.length) hsafe3.1
      have hvis3 : t3.visible = t2.visible :=
        run_visible adv t2 (pen3.ops.drop pen2.ops.length) hsafe3.2.1
      let pen4 := framePenReset pen3
      let t4 := Term.run adv t3 (pen4.ops.drop pen3.ops.length)
      have hreset := run_penReset adv t3 pen3 hpen3 hok3
      have ht4 : t4.grid = t3.grid ∧ t4.pen = defaultStyle ∧ t4.pos = t3.pos ∧
          t4.region = t3.region ∧ t4.visible = t3.visible ∧ t4.tables = t3.tables ∧
          pen4.style = defaultStyle ∧ pen4.pos = pen3.pos ∧ pen4.visible = pen3.visible := by
        simpa [t4, pen4] using hreset
      let pen5 := frameCursor pen4 cur'
      let t5 := Term.run adv t4 (pen5.ops.drop pen4.ops.length)
      have hcurun :=
        run_frameCursor adv t4 pen4 cur'
          (by
            rw [ht4.2.2.1, ht4.2.2.2.2.2.2.2.1]
            exact hpos3)
          (by
            rw [ht4.2.2.2.2.1, hvis3, hscroll.2.2.2.1, ht1.2.2.2.2.2.1,
              ht4.2.2.2.2.2.2.2.2, frameRows_visible, hscroll.2.2.2.2.2.2.1])
          (by
            intro hv
            have hb := hcur hv
            have hsz : t4.grid.size = next.size := by
              rw [ht4.1, hsize3]
            exact ⟨by rw [hsz]; exact hb.1, by rw [hsz]; exact hb.2⟩)
      let pen6 := frameSyncEnd pen5 caps
      let t6 := Term.run adv t5 (pen6.ops.drop pen5.ops.length)
      have hsync := run_syncEnd adv t5 pen5 caps
      have ht6 : t6.grid = t5.grid ∧ t6.pen = t5.pen ∧ t6.pos = t5.pos ∧ t6.region = t5.region ∧
          t6.visible = t5.visible ∧ t6.tables = t5.tables := by
        simpa [t6, pen6] using hsync
      have hrun : Term.run adv t pen6.ops = t6 := by
        have e2 := frameScroll_extends pen1 prev hint
        have e3 := frameRows_extends tables prev2 next pen2
        have e4 := framePenReset_extends pen3
        have e5 := frameCursor_extends pen4 cur'
        have e6 := frameSyncEnd_extends pen5 caps
        rw [run_extends adv t pen5.ops pen6.ops e6]
        rw [run_extends adv t pen4.ops pen5.ops e5]
        rw [run_extends adv t pen3.ops pen4.ops e4]
        rw [run_extends adv t pen2.ops pen3.ops e3]
        rw [run_extends adv t pen1.ops pen2.ops e2]
      change (Term.run adv t pen6.ops).Shows next cur' = true
      rw [hrun]
      apply Shows_pack t6 next cur'
      · rw [ht6.1, hcurun.1, ht4.1, hsize3]
      · rw [ht6.1, hcurun.1, ht4.1]
        exact hcells3
      · rw [ht6.2.1, hcurun.2.1, ht4.2.1]
      · rw [ht6.2.2.2.1, hcurun.2.2.1, ht4.2.2.2.1, hregion3, hscroll.2.2.1]
        have hsz : t6.grid.size.rows = t2.grid.size.rows := by
          rw [ht6.1, hcurun.1, ht4.1, hsize3, hscroll.1, hsize2]
        rw [hsz]
      · intro hv
        refine ⟨?_, ?_⟩
        · rw [ht6.2.2.2.2.1, hcurun.2.2.2.2.1, hv]
        · rw [ht6.2.2.1]
          exact hcurun.2.2.2.2.2.1 hv
      · intro hv
        rw [ht6.2.2.2.2.1, hcurun.2.2.2.2.1, hv]

end Hemoterm
