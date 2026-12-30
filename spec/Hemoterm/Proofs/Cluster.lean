import Hemoterm.Proofs.Paint

namespace Hemoterm

open Hemoterm.Grid
open Hemoterm.Style
open Hemoterm.Width

theorem cellOk_glyph (tables : Tables) (cell : Cell)
    (h : cellOk tables cell = true) (ht : cell.kind ≠ .tail) :
    ∃ text, glyphText tables cell.glyph = some text ∧
      text.toList.all (fun c => !unsafeScalar c) = true ∧
      clusterWidth text ≠ 0 ∧
      Hemoterm.Grapheme.singleCluster text.toList = true ∧
      Hemoterm.Grapheme.writesContinue text.toList = true ∧
      normalize text = text ∧
      putWidth text = cellWidthOf cell := by
  unfold cellOk at h
  rw [ite_eq_right ht] at h
  by_cases hstyle : cell.style ≥ tables.styles.length
  · rw [ite_eq_left hstyle] at h
    cases h
  · rw [ite_eq_right hstyle] at h
    cases hg : glyphText tables cell.glyph with
    | none => simp [hg] at h
    | some text =>
      simp [hg] at h
      have hsafe : text.toList.all (fun c => !unsafeScalar c) = true := by
        simp [List.all_eq_true]
        exact h.1.1.1.1.1
      exact ⟨text, rfl, hsafe, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem glyphChars_of_text (tables : Tables) (glyph : Nat) (text : String)
    (h : glyphText tables glyph = some text) :
    glyphChars tables glyph = text.toList := by
  unfold glyphText at h
  unfold glyphChars
  by_cases hg : glyph ≥ clusterBit
  · simp [hg] at h ⊢
    simp [h]
  · simp [hg] at h ⊢
    by_cases hvalid : glyph.isValidChar
    · simp [hvalid] at h
      rw [← h]
      simp
    · simp [hvalid] at h

theorem glyphChars_ok (tables : Tables) (cell : Cell)
    (h : cellOk tables cell = true) (ht : cell.kind ≠ .tail) :
    ∃ text, glyphText tables cell.glyph = some text ∧
      glyphChars tables cell.glyph = text.toList ∧
      Hemoterm.Grapheme.writesContinue text.toList = true := by
  obtain ⟨text, htext, _, _, _, hcont, _, _⟩ := cellOk_glyph tables cell h ht
  exact ⟨text, htext, glyphChars_of_text tables cell.glyph text htext, hcont⟩

theorem applyWrite_continue (adv : Adversary) (t : Term) (c : Char)
    (h : Hemoterm.Grapheme.continuesCluster t.pending c = true) :
    applyWrite adv t c =
      { paintText adv t t.clusterRow t.clusterCol (String.ofList (t.pending ++ [c])) with
        pending := t.pending ++ [c] } := by
  unfold applyWrite
  simp [h]

theorem paintCell_clusterRow (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary) :
    (paintCell t row col width glyph styleIx adv).clusterRow = t.clusterRow := by
  unfold paintCell
  cases t.grid.cells.getD row [] with
  | nil => rfl
  | cons head rest =>
    by_cases hfit : col + width > (head :: rest).length
    · have hlt : rest.length + 1 < col + width := by omega
      simp [hlt]
    · have hlt : ¬ rest.length + 1 < col + width := by omega
      simp [hlt]

theorem paintCell_clusterCol (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary) :
    (paintCell t row col width glyph styleIx adv).clusterCol = t.clusterCol := by
  unfold paintCell
  cases t.grid.cells.getD row [] with
  | nil => rfl
  | cons head rest =>
    by_cases hfit : col + width > (head :: rest).length
    · have hlt : rest.length + 1 < col + width := by omega
      simp [hlt]
    · have hlt : ¬ rest.length + 1 < col + width := by omega
      simp [hlt]

theorem paintText_clusterRow (adv : Adversary) (t : Term) (row col : Nat) (text : String) :
    (paintText adv t row col text).clusterRow = t.clusterRow := by
  unfold paintText
  simp [paintCell_clusterRow]

theorem paintText_clusterCol (adv : Adversary) (t : Term) (row col : Nat) (text : String) :
    (paintText adv t row col text).clusterCol = t.clusterCol := by
  unfold paintText
  simp [paintCell_clusterCol]

def runWrites (adv : Adversary) (t : Term) : List Char → Term
  | [] => t
  | c :: rest => runWrites adv (applyWrite adv t c) rest

theorem runWrites_nil (adv : Adversary) (t : Term) :
    runWrites adv t [] = t :=
  rfl

theorem runWrites_cons (adv : Adversary) (t : Term) (c : Char) (rest : List Char) :
    runWrites adv t (c :: rest) = runWrites adv (applyWrite adv t c) rest :=
  rfl

theorem writesContinueWalk_cons (pending : List Char) (d : Char) (ds : List Char)
    (h : Hemoterm.Grapheme.writesContinue.writesContinueWalk pending (d :: ds) = true) :
    Hemoterm.Grapheme.continuesCluster pending d = true ∧
      Hemoterm.Grapheme.writesContinue.writesContinueWalk (pending ++ [d]) ds = true := by
  simp [Hemoterm.Grapheme.writesContinue.writesContinueWalk, Bool.and_eq_true] at h
  exact h

theorem applyWrite_start_pending (adv : Adversary) (t : Term) (row col : Nat) (c : Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hcont : Hemoterm.Grapheme.continuesCluster t.pending c = false) :
    (applyWrite adv t c).pending = [c] ∧
      (applyWrite adv t c).clusterRow = row ∧
      (applyWrite adv t c).clusterCol = col ∧
      (applyWrite adv t c).grid =
        (paintText adv t row col (String.singleton c)).grid := by
  have hrow : t.rowOf = row := rowOf_known t row col hp
  have hcol : t.colOf adv = col := colOf_known adv t row col hp
  have hbounds : ¬ (row ≥ t.grid.size.rows ∨ col ≥ t.grid.size.cols) := by
    omega
  rw [applyWrite_no_continue adv t c hcont]
  simp [hrow, hcol, hbounds]

theorem applyWrite_fresh_pending (adv : Adversary) (t : Term) (row col : Nat) (c : Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hpend : t.pending = []) :
    (applyWrite adv t c).pending = [c] ∧
      (applyWrite adv t c).clusterRow = row ∧
      (applyWrite adv t c).clusterCol = col ∧
      (applyWrite adv t c).grid =
        (paintText adv t row col (String.singleton c)).grid :=
  applyWrite_start_pending adv t row col c hp hr hc (by simp [hpend, continuesCluster_nil])

theorem runWrites_continue (adv : Adversary) (t : Term) (row col : Nat)
    (pending rest : List Char)
    (hpend : t.pending = pending)
    (hrow : t.clusterRow = row)
    (hcol : t.clusterCol = col)
    (hne : pending ≠ [])
    (hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk pending rest = true) :
    (runWrites adv t rest).pending = pending ++ rest ∧
      (runWrites adv t rest).clusterRow = row ∧
      (runWrites adv t rest).clusterCol = col := by
  induction rest generalizing t pending with
  | nil =>
    simp [runWrites, hpend, hrow, hcol]
  | cons d ds ih =>
    have hw := writesContinueWalk_cons pending d ds hwalk
    have hcont : Hemoterm.Grapheme.continuesCluster t.pending d = true := by
      rw [hpend]
      exact hw.1
    have hstep := applyWrite_continue adv t d hcont
    have hpend' : (applyWrite adv t d).pending = pending ++ [d] := by
      rw [hstep, hpend]
    have hrow' : (applyWrite adv t d).clusterRow = row := by
      rw [hstep]
      change (paintText adv t t.clusterRow t.clusterCol
          (String.ofList (t.pending ++ [d]))).clusterRow = row
      rw [paintText_clusterRow, hrow]
    have hcol' : (applyWrite adv t d).clusterCol = col := by
      rw [hstep]
      change (paintText adv t t.clusterRow t.clusterCol
          (String.ofList (t.pending ++ [d]))).clusterCol = col
      rw [paintText_clusterCol, hcol]
    have hne' : pending ++ [d] ≠ [] := by simp
    have ih' := ih (applyWrite adv t d) (pending ++ [d]) hpend' hrow' hcol' hne' hw.2
    simpa [runWrites, List.append_assoc] using ih'

theorem writesContinue_cons (c : Char) (rest : List Char) :
    Hemoterm.Grapheme.writesContinue (c :: rest) =
      Hemoterm.Grapheme.writesContinue.writesContinueWalk [c] rest :=
  rfl

theorem writesContinueWalk_append_last (pending rest : List Char) (d : Char)
    (h : Hemoterm.Grapheme.writesContinue.writesContinueWalk pending (rest ++ [d]) = true) :
    Hemoterm.Grapheme.continuesCluster (pending ++ rest) d = true := by
  induction rest generalizing pending with
  | nil =>
    simp [Hemoterm.Grapheme.writesContinue.writesContinueWalk] at h
    simpa using h
  | cons e es ih =>
    have hw := writesContinueWalk_cons pending e (es ++ [d]) (by simpa using h)
    have := ih (pending ++ [e]) hw.2
    simpa [List.append_assoc] using this

theorem runWrites_append (adv : Adversary) (t : Term) (xs ys : List Char) :
    runWrites adv t (xs ++ ys) = runWrites adv (runWrites adv t xs) ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons c rest ih =>
    simp [runWrites, ih]

theorem runWrites_append_last (adv : Adversary) (t : Term) (init : List Char) (last : Char) :
    runWrites adv t (init ++ [last]) = applyWrite adv (runWrites adv t init) last := by
  rw [runWrites_append]
  rfl

theorem applyWrite_continue_grid (adv : Adversary) (t : Term) (c : Char)
    (h : Hemoterm.Grapheme.continuesCluster t.pending c = true) :
    (applyWrite adv t c).grid =
      (paintText adv t t.clusterRow t.clusterCol (String.ofList (t.pending ++ [c]))).grid := by
  rw [applyWrite_continue adv t c h]

theorem applyWrite_continue_other_row (adv : Adversary) (t : Term) (c : Char) (other : Nat)
    (h : Hemoterm.Grapheme.continuesCluster t.pending c = true)
    (hother : other ≠ t.clusterRow) :
    (applyWrite adv t c).grid.cells.getD other [] = t.grid.cells.getD other [] := by
  rw [applyWrite_continue_grid adv t c h]
  exact paintText_other_row adv t t.clusterRow t.clusterCol _ other hother

theorem applyWrite_start_other_row (adv : Adversary) (t : Term) (row col : Nat) (c : Char)
    (other : Nat)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hcont : Hemoterm.Grapheme.continuesCluster t.pending c = false)
    (hother : other ≠ row) :
    (applyWrite adv t c).grid.cells.getD other [] = t.grid.cells.getD other [] := by
  have hfresh := applyWrite_start_pending adv t row col c hp hr hc hcont
  rw [hfresh.2.2.2]
  exact paintText_other_row adv t row col (String.singleton c) other hother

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

theorem runWrites_size (adv : Adversary) (t : Term) (chars : List Char) :
    (runWrites adv t chars).grid.size = t.grid.size := by
  induction chars generalizing t with
  | nil => rfl
  | cons c rest ih =>
    rw [runWrites_cons, ih, applyWrite_size]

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

theorem runWrites_row_length (adv : Adversary) (t : Term) (chars : List Char) (row : Nat) :
    ((runWrites adv t chars).grid.cells.getD row []).length =
      (t.grid.cells.getD row []).length := by
  induction chars generalizing t with
  | nil => rfl
  | cons c rest ih =>
    rw [runWrites_cons, ih, applyWrite_row_length]

theorem runWrites_cluster_state (adv : Adversary) (t : Term) (row col : Nat)
    (c : Char) (rest : List Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hpend : t.pending = [])
    (hw : Hemoterm.Grapheme.writesContinue (c :: rest) = true) :
    (runWrites adv t (c :: rest)).pending = c :: rest ∧
      (runWrites adv t (c :: rest)).clusterRow = row ∧
      (runWrites adv t (c :: rest)).clusterCol = col := by
  have hfresh := applyWrite_fresh_pending adv t row col c hp hr hc hpend
  have hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk [c] rest = true := by
    simpa [writesContinue_cons] using hw
  have hcont :=
    runWrites_continue adv (applyWrite adv t c) row col [c] rest
      hfresh.1 hfresh.2.1 hfresh.2.2.1 (by simp) hwalk
  simpa [runWrites, List.cons_append] using hcont

theorem writesContinueWalk_append_left (pending rest extra : List Char)
    (h : Hemoterm.Grapheme.writesContinue.writesContinueWalk pending (rest ++ extra) = true) :
    Hemoterm.Grapheme.writesContinue.writesContinueWalk pending rest = true := by
  induction rest generalizing pending with
  | nil => simp [Hemoterm.Grapheme.writesContinue.writesContinueWalk]
  | cons d ds ih =>
    have hw := writesContinueWalk_cons pending d (ds ++ extra) (by simpa using h)
    simp [Hemoterm.Grapheme.writesContinue.writesContinueWalk, hw.1, ih (pending ++ [d]) hw.2]

theorem writesContinueWalk_prefix (pending : List Char) (xs ys : List Char)
    (hp : xs.IsPrefix ys)
    (h : Hemoterm.Grapheme.writesContinue.writesContinueWalk pending ys = true) :
    Hemoterm.Grapheme.writesContinue.writesContinueWalk pending xs = true := by
  induction xs generalizing pending ys with
  | nil => simp [Hemoterm.Grapheme.writesContinue.writesContinueWalk]
  | cons d ds ih =>
    cases ys with
    | nil =>
      simp [List.IsPrefix] at hp
    | cons e es =>
      have he : d = e := (List.cons_prefix_cons.mp hp).1
      have hds : ds.IsPrefix es := (List.cons_prefix_cons.mp hp).2
      subst he
      have hw := writesContinueWalk_cons pending d es h
      simp [Hemoterm.Grapheme.writesContinue.writesContinueWalk, hw.1]
      exact ih (pending ++ [d]) es hds hw.2

theorem writesContinue_prefix (c : Char) (xs ys : List Char)
    (hp : xs.IsPrefix ys)
    (hw : Hemoterm.Grapheme.writesContinue (c :: ys) = true) :
    Hemoterm.Grapheme.writesContinue (c :: xs) = true := by
  simp [writesContinue_cons] at hw ⊢
  exact writesContinueWalk_prefix [c] xs ys hp hw

theorem writesContinue_dropLast (c : Char) (rest : List Char)
    (hw : Hemoterm.Grapheme.writesContinue (c :: rest) = true)
    (hne : rest ≠ []) :
    Hemoterm.Grapheme.writesContinue (c :: rest).dropLast = true := by
  cases rest with
  | nil => cases hne rfl
  | cons d ds =>
    have hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk [c] (d :: ds) = true := by
      simpa [writesContinue_cons] using hw
    have hsplit : d :: ds = (d :: ds).dropLast ++ [(d :: ds).getLast (List.cons_ne_nil d ds)] :=
      (List.dropLast_concat_getLast (List.cons_ne_nil d ds)).symm
    have hleft :=
      writesContinueWalk_append_left [c] (d :: ds).dropLast [(d :: ds).getLast (List.cons_ne_nil d ds)]
        (by rw [← hsplit]; exact hwalk)
    rw [List.dropLast_cons_cons]
    cases hdrop : (d :: ds).dropLast with
    | nil =>
      simp [writesContinue_cons, Hemoterm.Grapheme.writesContinue.writesContinueWalk]
    | cons e es =>
      simpa [writesContinue_cons, hdrop] using hleft

theorem ofList_singleton (c : Char) : String.ofList [c] = String.singleton c := by
  apply String.ext
  simp

theorem runWrites_cluster_grid (adv : Adversary) (t : Term) (row col : Nat)
    (c : Char) (rest : List Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hpend : t.pending = [])
    (hw : Hemoterm.Grapheme.writesContinue (c :: rest) = true) :
    (runWrites adv t (c :: rest)).grid =
      (paintText adv (runWrites adv t (c :: rest).dropLast) row col
        (String.ofList (c :: rest))).grid := by
  cases rest with
  | nil =>
    have hfresh := applyWrite_fresh_pending adv t row col c hp hr hc hpend
    simp [runWrites, List.dropLast, hfresh.2.2.2]
  | cons d ds =>
    let chars := c :: d :: ds
    let init := chars.dropLast
    let last := chars.getLast (List.cons_ne_nil c (d :: ds))
    have hchars : chars = init ++ [last] :=
      (List.dropLast_concat_getLast (List.cons_ne_nil c (d :: ds))).symm
    have hinit : init = c :: (d :: ds).dropLast := List.dropLast_cons_cons
    have hdrop := writesContinue_dropLast c (d :: ds) hw (List.cons_ne_nil d ds)
    have hstate :=
      runWrites_cluster_state adv t row col c (d :: ds).dropLast hp hr hc hpend (by
        simpa [List.dropLast_cons_cons] using hdrop)
    have hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk [c] (d :: ds) = true := by
      simpa [writesContinue_cons] using hw
    have hlast : last = (d :: ds).getLast (List.cons_ne_nil d ds) := by
      simp [last, chars]
    have hsplit : d :: ds = (d :: ds).dropLast ++ [last] := by
      rw [hlast]
      exact (List.dropLast_concat_getLast (List.cons_ne_nil d ds)).symm
    have hcontInit : Hemoterm.Grapheme.continuesCluster init last = true := by
      have := writesContinueWalk_append_last [c] (d :: ds).dropLast last (by
        rw [← hsplit]
        exact hwalk)
      simpa [hinit, List.cons_append] using this
    have hpendInit : (runWrites adv t init).pending = init := by
      rw [hinit]
      exact hstate.1
    have hrowInit : (runWrites adv t init).clusterRow = row := by
      rw [hinit]
      exact hstate.2.1
    have hcolInit : (runWrites adv t init).clusterCol = col := by
      rw [hinit]
      exact hstate.2.2
    have hcont : Hemoterm.Grapheme.continuesCluster (runWrites adv t init).pending last = true := by
      rw [hpendInit]
      exact hcontInit
    have hrun : runWrites adv t chars = applyWrite adv (runWrites adv t init) last := by
      rw [hchars, runWrites_append_last]
    change (runWrites adv t chars).grid =
      (paintText adv (runWrites adv t init) row col (String.ofList chars)).grid
    rw [hrun, applyWrite_continue_grid adv _ last hcont, hrowInit, hcolInit, hpendInit, hchars]

theorem runWrites_pen (adv : Adversary) (t : Term) (chars : List Char) :
    (runWrites adv t chars).pen = t.pen := by
  induction chars generalizing t with
  | nil => rfl
  | cons c rest ih =>
    rw [runWrites_cons, ih, applyWrite_pen]

def clustersCanonical (tables : Tables) : Bool :=
  (List.range tables.clusters.length).all fun ix =>
    match tables.clusters[ix]? with
    | some text =>
      decide (text.toList.length ≠ 1) && (internCluster tables text).2 == clusterBit + ix
    | none => false

theorem internCluster_multi (tables : Tables) (text : String)
    (h : text.toList.length ≠ 1) :
    internCluster tables text =
      match tables.clusters.findIdx? (· == text) with
      | some i => (tables, clusterBit + i)
      | none =>
        ({ tables with clusters := tables.clusters ++ [text] },
          clusterBit + tables.clusters.length) := by
  unfold internCluster
  cases ht : text.toList with
  | nil => rfl
  | cons c rest =>
    cases rest with
    | nil => simp [ht] at h
    | cons d ds => rfl

theorem internCluster_canonical (tables : Tables) (ix : Nat)
    (hc : clustersCanonical tables = true) (hi : ix < tables.clusters.length) :
    (internCluster tables (tables.clusters[ix])).2 = clusterBit + ix := by
  have hmem : ix ∈ List.range tables.clusters.length := List.mem_range.mpr hi
  have hall := (List.all_eq_true.mp hc) ix hmem
  simp [List.getElem?_eq_getElem hi] at hall
  exact hall.2

theorem internCluster_prefix (base grown : Tables) (ix : Nat)
    (hp : tablesPrefix base grown)
    (hc : clustersCanonical base = true)
    (hi : ix < base.clusters.length) :
    internCluster grown (base.clusters[ix]) = (grown, clusterBit + ix) := by
  have hcanon := internCluster_canonical base ix hc hi
  have hlen : (base.clusters[ix]).toList.length ≠ 1 := by
    have hmem : ix ∈ List.range base.clusters.length := List.mem_range.mpr hi
    have hall := (List.all_eq_true.mp hc) ix hmem
    simp [List.getElem?_eq_getElem hi] at hall
    exact hall.1
  have hfind : base.clusters.findIdx? (· == base.clusters[ix]) = some ix := by
    rw [internCluster_multi base _ hlen] at hcanon
    split at hcanon
    · rename_i i hsome
      simp at hcanon
      simpa [hcanon] using hsome
    · simp at hcanon
      omega
  obtain ⟨extra, hg⟩ := hp.2
  have hfindG : grown.clusters.findIdx? (· == base.clusters[ix]) = some ix := by
    rw [hg, List.findIdx?_append, hfind]
    simp
  rw [internCluster_multi grown _ hlen, hfindG]

theorem paintText_cell (adv : Adversary) (t : Term) (row col : Nat) (text : String)
    (hnorm : normalize text = text)
    (_hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hfit : col + putWidth text ≤ t.grid.size.cols) :
    let width := putWidth text
    let glyph := (internCluster (internStyle t.tables t.pen).1 text).2
    let styleIx := (internStyle t.tables t.pen).2
    getCell ((paintText adv t row col text).grid.cells.getD row []) col =
      { glyph, style := styleIx, kind := if width = 2 then .lead else .narrow } := by
  have hwidth : putWidth text = 1 ∨ putWidth text = 2 := putWidth_one_or_two text
  have hcut : ¬ (putWidth text = 2 ∧ col + 1 ≥ t.grid.size.cols) := by
    intro hcut
    have : col + 2 ≤ t.grid.size.cols := by
      simpa [hcut.1] using hfit
    omega
  unfold paintText
  simp [hnorm, hcut]
  have hne' :
      ({ t with tables := (internStyle t.tables t.pen).1 } : Term).grid.cells.getD row [] ≠ [] := hne
  have hfit' :
      col + putWidth text ≤
        (({ t with tables := (internCluster (internStyle t.tables t.pen).1 text).1 } : Term).grid.cells.getD
          row []).length := by
    change col + putWidth text ≤ (t.grid.cells.getD row []).length
    rw [hlen]
    exact hfit
  have hfitRow :
      col + putWidth text ≤ (t.grid.cells.getD row []).length := by
    rw [hlen]
    exact hfit
  have hne'' :
      ({ t with
          tables := (internCluster (internStyle t.tables t.pen).1 text).1 } : Term).grid.cells.getD
        row [] ≠ [] := by
    simpa using hne
  change getCell
      ((paintCell
          { t with tables := (internCluster (internStyle t.tables t.pen).1 text).1 }
          row col (putWidth text)
          (internCluster (internStyle t.tables t.pen).1 text).2
          (internStyle t.tables t.pen).2 adv).grid.cells.getD row [])
      col =
    { glyph := (internCluster (internStyle t.tables t.pen).1 text).2,
      style := (internStyle t.tables t.pen).2,
      kind := if putWidth text = 2 then .lead else .narrow }
  rw [paintCell_row _ row col (putWidth text)
    (internCluster (internStyle t.tables t.pen).1 text).2
    (internStyle t.tables t.pen).2 adv hne'' hfit']
  have hc' : col < (t.grid.cells.getD row []).length := by
    rw [hlen]
    exact hc
  exact getCell_writeRow_col adv
    (internCluster (internStyle t.tables t.pen).1 text).1
    (t.grid.cells.getD row [])
    t.step row col (putWidth text)
    (internCluster (internStyle t.tables t.pen).1 text).2
    (internStyle t.tables t.pen).2
    hc' hwidth hfitRow

theorem runWrites_cluster_cell (adv : Adversary) (t : Term) (row col : Nat)
    (c : Char) (rest : List Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (_hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hpend : t.pending = [])
    (hw : Hemoterm.Grapheme.writesContinue (c :: rest) = true)
    (hnorm : normalize (String.ofList (c :: rest)) = String.ofList (c :: rest))
    (hfit : col + putWidth (String.ofList (c :: rest)) ≤ t.grid.size.cols) :
    let text := String.ofList (c :: rest)
    let before := runWrites adv t (c :: rest).dropLast
    let width := putWidth text
    let glyph := (internCluster (internStyle before.tables before.pen).1 text).2
    let styleIx := (internStyle before.tables before.pen).2
    getCell ((runWrites adv t (c :: rest)).grid.cells.getD row []) col =
      { glyph, style := styleIx, kind := if width = 2 then .lead else .narrow } := by
  let text := String.ofList (c :: rest)
  let before := runWrites adv t (c :: rest).dropLast
  have hgrid := runWrites_cluster_grid adv t row col c rest hp hr hc hpend hw
  have hsize : before.grid.size = t.grid.size := runWrites_size adv t _
  have hrB : row < before.grid.size.rows := by
    rw [hsize]
    exact hr
  have hcB : col < before.grid.size.cols := by
    rw [hsize]
    exact hc
  have hlenB : (before.grid.cells.getD row []).length = before.grid.size.cols := by
    rw [runWrites_row_length, hsize, hlen]
  have hneB : before.grid.cells.getD row [] ≠ [] := by
    intro hempty
    have : (before.grid.cells.getD row []).length = 0 := by
      rw [hempty]
      rfl
    have hcols : t.grid.size.cols ≥ 1 := by
      have : col < t.grid.size.cols := hc
      omega
    rw [hlenB, hsize] at this
    omega
  have hfitB : col + putWidth text ≤ before.grid.size.cols := by
    rw [hsize]
    exact hfit
  have hcell := paintText_cell adv before row col text hnorm hrB hcB hneB hlenB hfitB
  rw [hgrid]
  exact hcell

theorem glyphText_scalar_inv (tables : Tables) (glyph : Nat) (text : String)
    (h : glyphText tables glyph = some text) (hlt : glyph < clusterBit) :
    glyph.isValidChar ∧ text = String.singleton (Char.ofNat glyph) := by
  have hcluster : ¬ glyph ≥ clusterBit := Nat.not_le_of_lt hlt
  unfold glyphText at h
  simp [hcluster] at h
  exact ⟨h.1, h.2.symm⟩

theorem glyphText_cluster_inv (tables : Tables) (glyph : Nat) (text : String)
    (h : glyphText tables glyph = some text) (hge : glyph ≥ clusterBit) :
    tables.clusters[glyph - clusterBit]? = some text := by
  unfold glyphText at h
  simp [hge] at h
  exact h

theorem internCluster_recovers (base grown : Tables) (glyph : Nat) (text : String)
    (hp : tablesPrefix base grown)
    (hc : clustersCanonical base = true)
    (htext : glyphText base glyph = some text) :
    (internCluster grown text).2 = glyph := by
  by_cases hlt : glyph < clusterBit
  · have hinv := glyphText_scalar_inv base glyph text htext hlt
    rw [hinv.2, internCluster_singleton]
    exact char_ofNat_glyph { glyph, style := 0, kind := .narrow } hinv.1
  · have hge : glyph ≥ clusterBit := Nat.le_of_not_gt hlt
    have hget := glyphText_cluster_inv base glyph text htext hge
    have hi : glyph - clusterBit < base.clusters.length := by
      cases hix : base.clusters[glyph - clusterBit]? with
      | none => simp [hix] at hget
      | some _ => exact (List.getElem?_eq_some_iff.mp hix).1
    have hcell : base.clusters[glyph - clusterBit] = text := by
      simpa [List.getElem?_eq_getElem hi] using hget
    have hpref := internCluster_prefix base grown (glyph - clusterBit) hp hc hi
    rw [hcell] at hpref
    have := congrArg Prod.snd hpref
    simp at this
    omega

theorem stableCell_of_canonical (tables : Tables) (cell : Cell) (text : String)
    (hcanonC : clustersCanonical tables = true)
    (htext : glyphText tables cell.glyph = some text) :
    stableCell tables cell =
      match text.toList with
      | [ch] => stableScalar ch
      | _ => false := by
  have hchars : glyphChars tables cell.glyph = text.toList :=
    glyphChars_of_text tables cell.glyph text htext
  by_cases hge : cell.glyph ≥ clusterBit
  · have hget := glyphText_cluster_inv tables cell.glyph text htext hge
    have hi : cell.glyph - clusterBit < tables.clusters.length := by
      cases hix : tables.clusters[cell.glyph - clusterBit]? with
      | none => simp [hix] at hget
      | some _ => exact (List.getElem?_eq_some_iff.mp hix).1
    have hmem : cell.glyph - clusterBit ∈ List.range tables.clusters.length :=
      List.mem_range.mpr hi
    have hall := (List.all_eq_true.mp hcanonC) _ hmem
    simp [List.getElem?_eq_getElem hi] at hall
    have hne1 : text.toList.length ≠ 1 := by
      have hcell : tables.clusters[cell.glyph - clusterBit] = text := by
        simpa [List.getElem?_eq_getElem hi] using hget
      rw [← hcell]
      exact hall.1
    simp [stableCell, hge]
    cases ht : text.toList with
    | nil => rfl
    | cons ch rest =>
      cases rest with
      | nil =>
        have : text.toList.length = 1 := by simp [ht]
        exact (hne1 this).elim
      | cons _ _ => rfl
  · have hlt : cell.glyph < clusterBit := Nat.lt_of_not_ge hge
    have hinv := glyphText_scalar_inv tables cell.glyph text htext hlt
    have hsing : text.toList = [Char.ofNat cell.glyph] := by
      rw [hinv.2]
      simp
    simp [stableCell, hge, hchars, hsing]

theorem glyphChars_ne_nil (tables : Tables) (cell : Cell)
    (h : cellOk tables cell = true) (ht : cell.kind ≠ .tail) :
    glyphChars tables cell.glyph ≠ [] := by
  obtain ⟨text, htext, _, _, hsingle, _, _, _⟩ := cellOk_glyph tables cell h ht
  rw [glyphChars_of_text tables cell.glyph text htext]
  intro hempty
  simp [Hemoterm.Grapheme.singleCluster, hempty] at hsingle

theorem glyphChars_cons (tables : Tables) (cell : Cell)
    (h : cellOk tables cell = true) (ht : cell.kind ≠ .tail) :
    ∃ c rest, glyphChars tables cell.glyph = c :: rest := by
  have hne := glyphChars_ne_nil tables cell h ht
  cases hchars : glyphChars tables cell.glyph with
  | nil => exact (hne hchars).elim
  | cons c rest => exact ⟨c, rest, rfl⟩

theorem ofList_toList (text : String) : String.ofList text.toList = text := by
  apply String.ext
  simp

theorem stepOp_write (adv : Adversary) (t : Term) (c : Char) :
    t.stepOp adv (.write c) = { applyWrite adv t c with step := t.step + 1 } := by
  simp [Term.stepOp, applyOp, applyWrite_step]

theorem stepOp_write_pending (adv : Adversary) (t : Term) (c : Char) :
    (t.stepOp adv (.write c)).pending = (applyWrite adv t c).pending := by
  simp [stepOp_write]

theorem stepOp_write_clusterRow (adv : Adversary) (t : Term) (c : Char) :
    (t.stepOp adv (.write c)).clusterRow = (applyWrite adv t c).clusterRow := by
  simp [stepOp_write]

theorem stepOp_write_clusterCol (adv : Adversary) (t : Term) (c : Char) :
    (t.stepOp adv (.write c)).clusterCol = (applyWrite adv t c).clusterCol := by
  simp [stepOp_write]

theorem stepOp_write_grid (adv : Adversary) (t : Term) (c : Char) :
    (t.stepOp adv (.write c)).grid = (applyWrite adv t c).grid := by
  simp [stepOp_write]

theorem stepOp_write_pos (adv : Adversary) (t : Term) (c : Char) :
    (t.stepOp adv (.write c)).pos = (applyWrite adv t c).pos := by
  simp [stepOp_write]

theorem stepOp_write_pen (adv : Adversary) (t : Term) (c : Char) :
    (t.stepOp adv (.write c)).pen = (applyWrite adv t c).pen := by
  simp [stepOp_write]

theorem stepOp_write_tables (adv : Adversary) (t : Term) (c : Char) :
    (t.stepOp adv (.write c)).tables = (applyWrite adv t c).tables := by
  simp [stepOp_write]

theorem run_map_write_cons (adv : Adversary) (t : Term) (c : Char) (rest : List Char) :
    Term.run adv t ((c :: rest).map Op.write) =
      Term.run adv (t.stepOp adv (.write c)) (rest.map Op.write) :=
  rfl

theorem run_map_write_append (adv : Adversary) (t : Term) (xs ys : List Char) :
    Term.run adv t ((xs ++ ys).map Op.write) =
      Term.run adv (Term.run adv t (xs.map Op.write)) (ys.map Op.write) := by
  induction xs generalizing t with
  | nil => rfl
  | cons c rest ih =>
    simp [List.map_cons, Term.run]
    rw [← List.map_append]
    exact ih _

theorem run_map_write_append_last (adv : Adversary) (t : Term) (init : List Char) (last : Char) :
    Term.run adv t ((init ++ [last]).map Op.write) =
      (Term.run adv t (init.map Op.write)).stepOp adv (.write last) := by
  rw [run_map_write_append]
  rfl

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

theorem run_writes_cells_length (adv : Adversary) (t : Term) (chars : List Char) :
    (Term.run adv t (chars.map Op.write)).grid.cells.length = t.grid.cells.length := by
  induction chars generalizing t with
  | nil => rfl
  | cons c rest ih =>
    rw [run_map_write_cons, ih, stepOp_write_grid, applyWrite_cells_length]

theorem run_writes_size (adv : Adversary) (t : Term) (chars : List Char) :
    (Term.run adv t (chars.map Op.write)).grid.size = t.grid.size := by
  induction chars generalizing t with
  | nil => rfl
  | cons c rest ih =>
    rw [run_map_write_cons, ih, stepOp_write_grid, applyWrite_size]

theorem run_writes_row_length (adv : Adversary) (t : Term) (chars : List Char) (row : Nat) :
    ((Term.run adv t (chars.map Op.write)).grid.cells.getD row []).length =
      (t.grid.cells.getD row []).length := by
  induction chars generalizing t with
  | nil => rfl
  | cons c rest ih =>
    rw [run_map_write_cons, ih, stepOp_write_grid, applyWrite_row_length]

theorem stepOp_start_pending (adv : Adversary) (t : Term) (row col : Nat) (c : Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hcont : Hemoterm.Grapheme.continuesCluster t.pending c = false) :
    (t.stepOp adv (.write c)).pending = [c] ∧
      (t.stepOp adv (.write c)).clusterRow = row ∧
      (t.stepOp adv (.write c)).clusterCol = col ∧
      (t.stepOp adv (.write c)).grid =
        (paintText adv t row col (String.singleton c)).grid := by
  have hfresh := applyWrite_start_pending adv t row col c hp hr hc hcont
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stepOp_write_pending]
    exact hfresh.1
  · rw [stepOp_write_clusterRow]
    exact hfresh.2.1
  · rw [stepOp_write_clusterCol]
    exact hfresh.2.2.1
  · rw [stepOp_write_grid]
    exact hfresh.2.2.2

theorem run_writes_continue (adv : Adversary) (t : Term) (row col : Nat)
    (pending rest : List Char)
    (hpend : t.pending = pending)
    (hrow : t.clusterRow = row)
    (hcol : t.clusterCol = col)
    (hne : pending ≠ [])
    (hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk pending rest = true) :
    (Term.run adv t (rest.map Op.write)).pending = pending ++ rest ∧
      (Term.run adv t (rest.map Op.write)).clusterRow = row ∧
      (Term.run adv t (rest.map Op.write)).clusterCol = col := by
  induction rest generalizing t pending with
  | nil =>
    simp [Term.run, hpend, hrow, hcol]
  | cons d ds ih =>
    have hw := writesContinueWalk_cons pending d ds hwalk
    have hcont : Hemoterm.Grapheme.continuesCluster t.pending d = true := by
      rw [hpend]
      exact hw.1
    have hstep := applyWrite_continue adv t d hcont
    have hpend' : (t.stepOp adv (.write d)).pending = pending ++ [d] := by
      rw [stepOp_write_pending, hstep, hpend]
    have hrow' : (t.stepOp adv (.write d)).clusterRow = row := by
      rw [stepOp_write_clusterRow, hstep]
      change (paintText adv t t.clusterRow t.clusterCol
          (String.ofList (t.pending ++ [d]))).clusterRow = row
      rw [paintText_clusterRow, hrow]
    have hcol' : (t.stepOp adv (.write d)).clusterCol = col := by
      rw [stepOp_write_clusterCol, hstep]
      change (paintText adv t t.clusterRow t.clusterCol
          (String.ofList (t.pending ++ [d]))).clusterCol = col
      rw [paintText_clusterCol, hcol]
    have hne' : pending ++ [d] ≠ [] := by simp
    have ih' := ih (t.stepOp adv (.write d)) (pending ++ [d]) hpend' hrow' hcol' hne' hw.2
    rw [run_map_write_cons]
    simpa [List.append_assoc] using ih'

theorem run_writes_continue_other_row (adv : Adversary) (t : Term) (row : Nat)
    (pending rest : List Char) (other : Nat)
    (hpend : t.pending = pending)
    (hrow : t.clusterRow = row)
    (hne : pending ≠ [])
    (hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk pending rest = true)
    (hother : other ≠ row) :
    (Term.run adv t (rest.map Op.write)).grid.cells.getD other [] =
      t.grid.cells.getD other [] := by
  induction rest generalizing t pending with
  | nil => rfl
  | cons d ds ih =>
    have hw := writesContinueWalk_cons pending d ds hwalk
    have hcont : Hemoterm.Grapheme.continuesCluster t.pending d = true := by
      rw [hpend]
      exact hw.1
    have hstep := applyWrite_continue adv t d hcont
    have hpend' : (t.stepOp adv (.write d)).pending = pending ++ [d] := by
      rw [stepOp_write_pending, hstep, hpend]
    have hrow' : (t.stepOp adv (.write d)).clusterRow = row := by
      rw [stepOp_write_clusterRow, hstep]
      change (paintText adv t t.clusterRow t.clusterCol
          (String.ofList (t.pending ++ [d]))).clusterRow = row
      rw [paintText_clusterRow, hrow]
    have hne' : pending ++ [d] ≠ [] := by simp
    have hgrid :
        (t.stepOp adv (.write d)).grid.cells.getD other [] = t.grid.cells.getD other [] := by
      rw [stepOp_write_grid]
      exact applyWrite_continue_other_row adv t d other hcont (by rw [hrow]; exact hother)
    have ih' := ih (t.stepOp adv (.write d)) (pending ++ [d]) hpend' hrow' hne' hw.2
    rw [run_map_write_cons, ih', hgrid]

theorem run_writes_cluster_other_row (adv : Adversary) (t : Term) (row col : Nat)
    (c : Char) (rest : List Char) (other : Nat)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hstart : Hemoterm.Grapheme.continuesCluster t.pending c = false)
    (hw : Hemoterm.Grapheme.writesContinue (c :: rest) = true)
    (hother : other ≠ row) :
    (Term.run adv t ((c :: rest).map Op.write)).grid.cells.getD other [] =
      t.grid.cells.getD other [] := by
  have hfresh := stepOp_start_pending adv t row col c hp hr hc hstart
  have hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk [c] rest = true := by
    simpa [writesContinue_cons] using hw
  have hgrid :
      (t.stepOp adv (.write c)).grid.cells.getD other [] = t.grid.cells.getD other [] := by
    rw [stepOp_write_grid]
    exact applyWrite_start_other_row adv t row col c other hp hr hc hstart hother
  have hrest :=
    run_writes_continue_other_row adv (t.stepOp adv (.write c)) row [c] rest other
      hfresh.1 hfresh.2.1 (by simp) hwalk hother
  rw [run_map_write_cons, hrest, hgrid]

theorem run_writes_cluster_state (adv : Adversary) (t : Term) (row col : Nat)
    (c : Char) (rest : List Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hstart : Hemoterm.Grapheme.continuesCluster t.pending c = false)
    (hw : Hemoterm.Grapheme.writesContinue (c :: rest) = true) :
    (Term.run adv t ((c :: rest).map Op.write)).pending = c :: rest ∧
      (Term.run adv t ((c :: rest).map Op.write)).clusterRow = row ∧
      (Term.run adv t ((c :: rest).map Op.write)).clusterCol = col := by
  have hfresh := stepOp_start_pending adv t row col c hp hr hc hstart
  have hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk [c] rest = true := by
    simpa [writesContinue_cons] using hw
  have hcont :=
    run_writes_continue adv (t.stepOp adv (.write c)) row col [c] rest
      hfresh.1 hfresh.2.1 hfresh.2.2.1 (by simp) hwalk
  rw [run_map_write_cons]
  simpa [List.cons_append] using hcont

theorem run_writes_cluster_grid (adv : Adversary) (t : Term) (row col : Nat)
    (c : Char) (rest : List Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hstart : Hemoterm.Grapheme.continuesCluster t.pending c = false)
    (hw : Hemoterm.Grapheme.writesContinue (c :: rest) = true) :
    (Term.run adv t ((c :: rest).map Op.write)).grid =
      (paintText adv (Term.run adv t ((c :: rest).dropLast.map Op.write)) row col
        (String.ofList (c :: rest))).grid := by
  cases rest with
  | nil =>
    have hfresh := stepOp_start_pending adv t row col c hp hr hc hstart
    simp [List.map, List.dropLast, Term.run, hfresh.2.2.2]
  | cons d ds =>
    let chars := c :: d :: ds
    let init := chars.dropLast
    let last := chars.getLast (List.cons_ne_nil c (d :: ds))
    have hchars : chars = init ++ [last] :=
      (List.dropLast_concat_getLast (List.cons_ne_nil c (d :: ds))).symm
    have hinit : init = c :: (d :: ds).dropLast := List.dropLast_cons_cons
    have hdrop := writesContinue_dropLast c (d :: ds) hw (List.cons_ne_nil d ds)
    have hstate :=
      run_writes_cluster_state adv t row col c (d :: ds).dropLast hp hr hc hstart (by
        simpa [List.dropLast_cons_cons] using hdrop)
    have hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk [c] (d :: ds) = true := by
      simpa [writesContinue_cons] using hw
    have hlast : last = (d :: ds).getLast (List.cons_ne_nil d ds) := by
      simp [last, chars]
    have hsplit : d :: ds = (d :: ds).dropLast ++ [last] := by
      rw [hlast]
      exact (List.dropLast_concat_getLast (List.cons_ne_nil d ds)).symm
    have hcontInit : Hemoterm.Grapheme.continuesCluster init last = true := by
      have := writesContinueWalk_append_last [c] (d :: ds).dropLast last (by
        rw [← hsplit]
        exact hwalk)
      simpa [hinit, List.cons_append] using this
    have hpendInit : (Term.run adv t (init.map Op.write)).pending = init := by
      rw [hinit]
      exact hstate.1
    have hrowInit : (Term.run adv t (init.map Op.write)).clusterRow = row := by
      rw [hinit]
      exact hstate.2.1
    have hcolInit : (Term.run adv t (init.map Op.write)).clusterCol = col := by
      rw [hinit]
      exact hstate.2.2
    have hcont :
        Hemoterm.Grapheme.continuesCluster (Term.run adv t (init.map Op.write)).pending last =
          true := by
      rw [hpendInit]
      exact hcontInit
    have hrun :
        Term.run adv t (chars.map Op.write) =
          (Term.run adv t (init.map Op.write)).stepOp adv (.write last) := by
      rw [hchars, run_map_write_append_last]
    change (Term.run adv t (chars.map Op.write)).grid =
      (paintText adv (Term.run adv t (init.map Op.write)) row col (String.ofList chars)).grid
    rw [hrun, stepOp_write_grid, applyWrite_continue_grid adv _ last hcont, hrowInit, hcolInit,
      hpendInit, hchars]

theorem applyWrite_start_pos (adv : Adversary) (t : Term) (row col : Nat) (c : Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hcont : Hemoterm.Grapheme.continuesCluster t.pending c = false) :
    (applyWrite adv t c).pos =
      (paintText adv t row col (String.singleton c)).pos := by
  have hrow : t.rowOf = row := rowOf_known t row col hp
  have hcol : t.colOf adv = col := colOf_known adv t row col hp
  have hbounds : ¬ (row ≥ t.grid.size.rows ∨ col ≥ t.grid.size.cols) := by
    omega
  rw [applyWrite_no_continue adv t c hcont]
  simp [hrow, hcol, hbounds]

theorem applyWrite_continue_pos (adv : Adversary) (t : Term) (c : Char)
    (h : Hemoterm.Grapheme.continuesCluster t.pending c = true) :
    (applyWrite adv t c).pos =
      (paintText adv t t.clusterRow t.clusterCol (String.ofList (t.pending ++ [c]))).pos := by
  rw [applyWrite_continue adv t c h]

theorem run_writes_cluster_pos (adv : Adversary) (t : Term) (row col : Nat)
    (c : Char) (rest : List Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (hstart : Hemoterm.Grapheme.continuesCluster t.pending c = false)
    (hw : Hemoterm.Grapheme.writesContinue (c :: rest) = true) :
    (Term.run adv t ((c :: rest).map Op.write)).pos =
      (paintText adv (Term.run adv t ((c :: rest).dropLast.map Op.write)) row col
        (String.ofList (c :: rest))).pos := by
  cases rest with
  | nil =>
    have hfresh := applyWrite_start_pos adv t row col c hp hr hc hstart
    have hsing : String.singleton c = String.ofList [c] :=
      String.singleton_eq_ofList.symm
    have hrun : Term.run adv t ([c].map Op.write) = t.stepOp adv (.write c) := rfl
    have hdrop : ([c] : List Char).dropLast = [] := rfl
    rw [hrun, stepOp_write_pos, hfresh, hdrop]
    change (paintText adv t row col (String.singleton c)).pos =
      (paintText adv (Term.run adv t []) row col (String.ofList [c])).pos
    rw [hsing]
    rfl
  | cons d ds =>
    let chars := c :: d :: ds
    let init := chars.dropLast
    let last := chars.getLast (List.cons_ne_nil c (d :: ds))
    have hchars : chars = init ++ [last] :=
      (List.dropLast_concat_getLast (List.cons_ne_nil c (d :: ds))).symm
    have hinit : init = c :: (d :: ds).dropLast := List.dropLast_cons_cons
    have hdrop := writesContinue_dropLast c (d :: ds) hw (List.cons_ne_nil d ds)
    have hstate :=
      run_writes_cluster_state adv t row col c (d :: ds).dropLast hp hr hc hstart (by
        simpa [List.dropLast_cons_cons] using hdrop)
    have hwalk : Hemoterm.Grapheme.writesContinue.writesContinueWalk [c] (d :: ds) = true := by
      simpa [writesContinue_cons] using hw
    have hlast : last = (d :: ds).getLast (List.cons_ne_nil d ds) := by
      simp [last, chars]
    have hsplit : d :: ds = (d :: ds).dropLast ++ [last] := by
      rw [hlast]
      exact (List.dropLast_concat_getLast (List.cons_ne_nil d ds)).symm
    have hcontInit : Hemoterm.Grapheme.continuesCluster init last = true := by
      have := writesContinueWalk_append_last [c] (d :: ds).dropLast last (by
        rw [← hsplit]
        exact hwalk)
      simpa [hinit, List.cons_append] using this
    have hpendInit : (Term.run adv t (init.map Op.write)).pending = init := by
      rw [hinit]
      exact hstate.1
    have hrowInit : (Term.run adv t (init.map Op.write)).clusterRow = row := by
      rw [hinit]
      exact hstate.2.1
    have hcolInit : (Term.run adv t (init.map Op.write)).clusterCol = col := by
      rw [hinit]
      exact hstate.2.2
    have hcont :
        Hemoterm.Grapheme.continuesCluster (Term.run adv t (init.map Op.write)).pending last =
          true := by
      rw [hpendInit]
      exact hcontInit
    have hrun :
        Term.run adv t (chars.map Op.write) =
          (Term.run adv t (init.map Op.write)).stepOp adv (.write last) := by
      rw [hchars, run_map_write_append_last]
    change (Term.run adv t (chars.map Op.write)).pos =
      (paintText adv (Term.run adv t (init.map Op.write)) row col (String.ofList chars)).pos
    rw [hrun, stepOp_write_pos, applyWrite_continue_pos adv _ last hcont, hrowInit, hcolInit,
      hpendInit, hchars]

theorem paintText_tail (adv : Adversary) (t : Term) (row col : Nat) (text : String)
    (hnorm : normalize text = text)
    (hc : col + 1 < t.grid.size.cols)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hwidth : putWidth text = 2) :
    getCell ((paintText adv t row col text).grid.cells.getD row []) (col + 1) =
      { glyph := 0, style := (internStyle t.tables t.pen).2, kind := .tail } := by
  have hcut' : ¬ t.grid.size.cols ≤ col + 1 := by omega
  unfold paintText
  simp [hnorm, hwidth, hcut']
  have hfit' :
      col + 2 ≤
        (({ t with
            tables := (internCluster (internStyle t.tables t.pen).1 text).1 } : Term).grid.cells.getD
          row []).length := by
    change col + 2 ≤ (t.grid.cells.getD row []).length
    rw [hlen]
    omega
  have hne'' :
      ({ t with
          tables := (internCluster (internStyle t.tables t.pen).1 text).1 } : Term).grid.cells.getD
        row [] ≠ [] := by
    simpa using hne
  change getCell
      ((paintCell
          { t with tables := (internCluster (internStyle t.tables t.pen).1 text).1 }
          row col 2
          (internCluster (internStyle t.tables t.pen).1 text).2
          (internStyle t.tables t.pen).2 adv).grid.cells.getD row [])
      (col + 1) =
    { glyph := 0, style := (internStyle t.tables t.pen).2, kind := .tail }
  rw [paintCell_row _ row col 2
    (internCluster (internStyle t.tables t.pen).1 text).2
    (internStyle t.tables t.pen).2 adv hne'' hfit']
  have hc' : col + 1 < (t.grid.cells.getD row []).length := by
    rw [hlen]
    exact hc
  exact getCell_writeRow_tail adv
    (internCluster (internStyle t.tables t.pen).1 text).1
    (t.grid.cells.getD row [])
    t.step row col
    (internCluster (internStyle t.tables t.pen).1 text).2
    (internStyle t.tables t.pen).2
    hc'

theorem run_writes_cluster_cell (adv : Adversary) (t : Term) (row col : Nat)
    (c : Char) (rest : List Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols)
    (_hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hstart : Hemoterm.Grapheme.continuesCluster t.pending c = false)
    (hw : Hemoterm.Grapheme.writesContinue (c :: rest) = true)
    (hnorm : normalize (String.ofList (c :: rest)) = String.ofList (c :: rest))
    (hfit : col + putWidth (String.ofList (c :: rest)) ≤ t.grid.size.cols) :
    let text := String.ofList (c :: rest)
    let before := Term.run adv t ((c :: rest).dropLast.map Op.write)
    let width := putWidth text
    let glyph := (internCluster (internStyle before.tables before.pen).1 text).2
    let styleIx := (internStyle before.tables before.pen).2
    getCell ((Term.run adv t ((c :: rest).map Op.write)).grid.cells.getD row []) col =
      { glyph, style := styleIx, kind := if width = 2 then .lead else .narrow } := by
  let text := String.ofList (c :: rest)
  let before := Term.run adv t ((c :: rest).dropLast.map Op.write)
  have hgrid := run_writes_cluster_grid adv t row col c rest hp hr hc hstart hw
  have hsize : before.grid.size = t.grid.size := run_writes_size adv t _
  have hrB : row < before.grid.size.rows := by
    rw [hsize]
    exact hr
  have hcB : col < before.grid.size.cols := by
    rw [hsize]
    exact hc
  have hlenB : (before.grid.cells.getD row []).length = before.grid.size.cols := by
    rw [run_writes_row_length, hsize, hlen]
  have hneB : before.grid.cells.getD row [] ≠ [] := by
    intro hempty
    have : (before.grid.cells.getD row []).length = 0 := by
      rw [hempty]
      rfl
    have hcols : t.grid.size.cols ≥ 1 := by
      have : col < t.grid.size.cols := hc
      omega
    rw [hlenB, hsize] at this
    omega
  have hfitB : col + putWidth text ≤ before.grid.size.cols := by
    rw [hsize]
    exact hfit
  have hcell := paintText_cell adv before row col text hnorm hrB hcB hneB hlenB hfitB
  rw [hgrid]
  exact hcell

theorem run_writes_cluster_tail (adv : Adversary) (t : Term) (row col : Nat)
    (c : Char) (rest : List Char)
    (hp : t.pos = .known row col)
    (hr : row < t.grid.size.rows) (hc : col + 1 < t.grid.size.cols)
    (_hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hstart : Hemoterm.Grapheme.continuesCluster t.pending c = false)
    (hw : Hemoterm.Grapheme.writesContinue (c :: rest) = true)
    (hnorm : normalize (String.ofList (c :: rest)) = String.ofList (c :: rest))
    (hwidth : putWidth (String.ofList (c :: rest)) = 2) :
    let before := Term.run adv t ((c :: rest).dropLast.map Op.write)
    getCell ((Term.run adv t ((c :: rest).map Op.write)).grid.cells.getD row []) (col + 1) =
      { glyph := 0, style := (internStyle before.tables before.pen).2, kind := .tail } := by
  let before := Term.run adv t ((c :: rest).dropLast.map Op.write)
  have hgrid := run_writes_cluster_grid adv t row col c rest hp hr (by omega) hstart hw
  have hsize : before.grid.size = t.grid.size := run_writes_size adv t _
  have hcB : col + 1 < before.grid.size.cols := by
    rw [hsize]
    exact hc
  have hlenB : (before.grid.cells.getD row []).length = before.grid.size.cols := by
    rw [run_writes_row_length, hsize, hlen]
  have hneB : before.grid.cells.getD row [] ≠ [] := by
    intro hempty
    have : (before.grid.cells.getD row []).length = 0 := by
      rw [hempty]
      rfl
    rw [hlenB, hsize] at this
    omega
  have hcell :=
    paintText_tail adv before row col (String.ofList (c :: rest)) hnorm hcB hneB hlenB hwidth
  rw [hgrid]
  exact hcell

theorem clusterWidthWalk_zero (rest : List Char) (pict emoji prepend : Bool) :
    clusterWidthList.walk rest 0 pict emoji prepend = 0 := by
  induction rest generalizing pict emoji prepend with
  | nil => simp [clusterWidthList.walk]
  | cons d ds ih =>
    simp [clusterWidthList.walk]
    exact ih _ _ _

theorem clusterWidthWalk_ge_width (rest : List Char) (width : Nat) (pict emoji prepend : Bool) :
    width ≤ clusterWidthList.walk rest width pict emoji prepend := by
  induction rest generalizing width pict emoji prepend with
  | nil => simp [clusterWidthList.walk]
  | cons d ds ih =>
    simp [clusterWidthList.walk]
    refine Nat.le_trans ?_ (ih _ _ _ _)
    split
    · rename_i hcond
      have hw : width = 1 := hcond.1
      omega
    · exact Nat.le_refl _

theorem clusterWidthWalk_ne_zero (rest : List Char) (width : Nat) (pict emoji prepend : Bool)
    (hw : width ≠ 0) :
    clusterWidthList.walk rest width pict emoji prepend ≠ 0 := by
  have := clusterWidthWalk_ge_width rest width pict emoji prepend
  omega

theorem clusterWidthList_ne_zero_head (c : Char) (rest : List Char)
    (h : clusterWidthList (c :: rest) ≠ 0) :
    scalarWidth c ≠ 0 := by
  intro hz
  apply h
  simp [clusterWidthList, hz]
  exact clusterWidthWalk_zero rest _ _ _

theorem clusterWidthWalk_mono (xs ys : List Char) (width : Nat) (pict emoji prepend : Bool)
    (hp : xs.IsPrefix ys) :
    clusterWidthList.walk xs width pict emoji prepend ≤
      clusterWidthList.walk ys width pict emoji prepend := by
  induction xs generalizing ys width pict emoji prepend with
  | nil =>
    simp [clusterWidthList.walk]
    exact clusterWidthWalk_ge_width ys width pict emoji prepend
  | cons d ds ih =>
    cases ys with
    | nil =>
      simp [List.IsPrefix] at hp
    | cons e es =>
      have he : d = e := (List.cons_prefix_cons.mp hp).1
      have hds : ds.IsPrefix es := (List.cons_prefix_cons.mp hp).2
      subst he
      simp [clusterWidthList.walk]
      exact ih es _ _ _ _ hds

theorem clusterWidthList_prefix (c : Char) (xs ys : List Char)
    (hp : xs.IsPrefix ys) :
    clusterWidthList (c :: xs) ≤ clusterWidthList (c :: ys) := by
  simp [clusterWidthList]
  exact clusterWidthWalk_mono xs ys _ _ _ _ hp

theorem putWidth_prefix_le (c : Char) (xs ys : List Char)
    (hp : xs.IsPrefix ys) :
    putWidth (String.ofList (c :: xs)) ≤ putWidth (String.ofList (c :: ys)) := by
  have hle := clusterWidthList_prefix c xs ys hp
  simp [putWidth, clusterWidth, String.toList_ofList]
  split <;> split <;> omega

theorem ofList_utf8_prefix (xs ys : List Char) (hp : xs.IsPrefix ys) :
    (String.ofList xs).utf8ByteSize ≤ (String.ofList ys).utf8ByteSize := by
  have h := List.prefix_iff_eq_append.mp hp
  rw [← h, String.ofList_append, String.utf8ByteSize_append]
  omega

theorem any_unsafe_prefix (xs ys : List Char) (hp : xs.IsPrefix ys)
    (h : ys.any unsafeScalar = false) :
    xs.any unsafeScalar = false := by
  have hr := List.prefix_iff_eq_append.mp hp
  rw [← hr, List.any_append, Bool.or_eq_false_iff] at h
  exact h.1

theorem clusterWidth_prefix_ne_zero (c : Char) (xs ys : List Char)
    (_hp : xs.IsPrefix ys)
    (h : clusterWidth (String.ofList (c :: ys)) ≠ 0) :
    clusterWidth (String.ofList (c :: xs)) ≠ 0 := by
  have hhead := clusterWidthList_ne_zero_head c ys (by
    simpa [clusterWidth, String.toList_ofList] using h)
  have hge := clusterWidthWalk_ge_width xs (scalarWidth c)
    (inFlag pictRanges c.toNat) false (inFlag prependRanges c.toNat)
  simp [clusterWidth, clusterWidthList, String.toList_ofList]
  omega

theorem replacement_toList : replacement.toList = [Char.ofNat 0xFFFD] := by
  simp [replacement]

theorem normalize_self_cases (text : String) (h : normalize text = text) :
    text = replacement ∨
      (text.toList.any unsafeScalar = false ∧
        clusterWidth text ≠ 0 ∧
          ¬ text.utf8ByteSize > 32 ∧
            ¬ text.toList.length > 8) := by
  rw [normalize_eq] at h
  split at h
  · exact Or.inl h.symm
  · rename_i hany
    split at h
    · exact Or.inl h.symm
    · rename_i hw
      split at h
      · exact Or.inl h.symm
      · rename_i hsz
        refine Or.inr ⟨?_, hw, ?_, ?_⟩
        · cases hb : text.toList.any unsafeScalar
          · rfl
          · exact (hany hb).elim
        · intro hb
          apply hsz
          simp [hb]
        · intro hl
          apply hsz
          simp [hl]

theorem normalize_ofList_prefix (c : Char) (xs ys : List Char)
    (hp : xs.IsPrefix ys)
    (hnorm : normalize (String.ofList (c :: ys)) = String.ofList (c :: ys)) :
    normalize (String.ofList (c :: xs)) = String.ofList (c :: xs) := by
  have hcons : (c :: xs) <+: (c :: ys) := List.cons_prefix_cons.mpr ⟨rfl, hp⟩
  cases normalize_self_cases _ hnorm with
  | inl hrep =>
    have hto : c :: ys = replacement.toList := by
      simpa [String.toList_ofList] using congrArg String.toList hrep
    have hys : ys = [] := by
      have : (c :: ys).length = 1 := by
        simp [hto, replacement_toList]
      cases ys with
      | nil => rfl
      | cons _ _ => simp at this
    have hxs : xs = [] := List.prefix_nil.mp (by simpa [hys] using hp)
    have hc : c = Char.ofNat 0xFFFD := by
      simp [hys, replacement_toList] at hto
      exact hto
    subst hxs
    subst hc
    simpa [replacement] using normalize_replacement
  | inr hok =>
    have hsafeP := any_unsafe_prefix (c :: xs) (c :: ys) hcons (by
      simpa [String.toList_ofList] using hok.1)
    have hwidthP := clusterWidth_prefix_ne_zero c xs ys hp hok.2.1
    have hlenP : ¬ (c :: xs).length > 8 := by
      have := List.IsPrefix.length_le hcons
      have : ¬ (c :: ys).length > 8 := by
        simpa [String.toList_ofList] using hok.2.2.2
      omega
    have hbytesP : ¬ (String.ofList (c :: xs)).utf8ByteSize > 32 := by
      have := ofList_utf8_prefix (c :: xs) (c :: ys) hcons
      omega
    have hany : (String.ofList (c :: xs)).toList.any unsafeScalar = false := by
      simpa [String.toList_ofList] using hsafeP
    have hnotAny : ¬ (String.ofList (c :: xs)).toList.any unsafeScalar = true := by
      rw [hany]
      simp
    have hnotSz :
        ¬ (((String.ofList (c :: xs)).utf8ByteSize > 32 ||
            (String.ofList (c :: xs)).toList.length > 8) = true) := by
      intro hsz
      have hcases :
          decide ((String.ofList (c :: xs)).utf8ByteSize > 32) = true ∨
            decide ((String.ofList (c :: xs)).toList.length > 8) = true :=
        (Bool.or_eq_true _ _).mp hsz
      cases hcases with
      | inl hb => exact hbytesP (of_decide_eq_true hb)
      | inr hl =>
        have : (c :: xs).length > 8 := by
          simpa [String.toList_ofList] using of_decide_eq_true hl
        exact hlenP this
    rw [normalize_eq, ite_eq_right hnotAny, ite_eq_right hwidthP, ite_eq_right hnotSz]

theorem paintText_writeRow (adv : Adversary) (t : Term) (row col : Nat) (text : String)
    (hnorm : normalize text = text)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hfit : col + putWidth text ≤ t.grid.size.cols) :
    (paintText adv t row col text).grid.cells.getD row [] =
      (writeRow adv (internCluster (internStyle t.tables t.pen).1 text).1
        (t.grid.cells.getD row []) t.step row col (putWidth text)
        (internCluster (internStyle t.tables t.pen).1 text).2
        (internStyle t.tables t.pen).2).2 := by
  have hcut : ¬ (putWidth text = 2 ∧ col + 1 ≥ t.grid.size.cols) := by
    intro hcut
    have : col + 2 ≤ t.grid.size.cols := by
      simpa [hcut.1] using hfit
    omega
  unfold paintText
  simp [hnorm, hcut]
  have hfit' :
      col + putWidth text ≤
        (({ t with
            tables := (internCluster (internStyle t.tables t.pen).1 text).1 } : Term).grid.cells.getD
          row []).length := by
    change col + putWidth text ≤ (t.grid.cells.getD row []).length
    rw [hlen]
    exact hfit
  have hne'' :
      ({ t with
          tables := (internCluster (internStyle t.tables t.pen).1 text).1 } : Term).grid.cells.getD
        row [] ≠ [] := by
    simpa using hne
  exact paintCell_row _ row col (putWidth text)
    (internCluster (internStyle t.tables t.pen).1 text).2
    (internStyle t.tables t.pen).2 adv hne'' hfit'

theorem paintText_pos (adv : Adversary) (t : Term) (row col : Nat) (text : String)
    (hnorm : normalize text = text)
    (hfit : col + putWidth text ≤ t.grid.size.cols) :
    (paintText adv t row col text).pos =
      afterWrite t row col (putWidth text)
        (match text.toList with
          | [ch] => stableScalar ch
          | _ => false) := by
  have hcut : ¬ (putWidth text = 2 ∧ col + 1 ≥ t.grid.size.cols) := by
    intro hcut
    have : col + 2 ≤ t.grid.size.cols := by
      simpa [hcut.1] using hfit
    omega
  unfold paintText
  simp [hnorm, hcut]
  have hsize :
      (paintCell
          { t with tables := (internCluster (internStyle t.tables t.pen).1 text).1 }
          row col (putWidth text)
          (internCluster (internStyle t.tables t.pen).1 text).2
          (internStyle t.tables t.pen).2 adv).grid.size =
        t.grid.size :=
    paintCell_size _ _ _ _ _ _ _
  have hnocut :
      (!decide (putWidth text = 2) || !decide (t.grid.size.cols ≤ col + 1)) = true := by
    by_cases hw : putWidth text = 2
    · have hlt : ¬ t.grid.size.cols ≤ col + 1 := by
        intro hle
        exact hcut ⟨hw, hle⟩
      simp [hw, hlt]
    · simp [hw]
  have hpos :
      (paintCell
          { t with tables := (internCluster (internStyle t.tables t.pen).1 text).1 }
          row col (putWidth text)
          (internCluster (internStyle t.tables t.pen).1 text).2
          (internStyle t.tables t.pen).2 adv).pos =
        t.pos :=
    paintCell_pos _ _ _ _ _ _ _
  unfold afterWrite
  rw [hsize, hpos]
  cases ht : text.toList with
  | nil => simp
  | cons ch rest =>
    cases rest with
    | nil => simp [hnocut]
    | cons _ _ => simp

end Hemoterm
