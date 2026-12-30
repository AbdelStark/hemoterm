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
      putWidth (normalize text) = cellWidthOf cell := by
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
        exact h.1.1.1.1
      exact ⟨text, rfl, hsafe, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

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
  obtain ⟨text, htext, _, _, _, hcont, _⟩ := cellOk_glyph tables cell h ht
  exact ⟨text, htext, glyphChars_of_text tables cell.glyph text htext, hcont⟩

theorem applyWrite_continue (adv : Adversary) (t : Term) (c : Char)
    (h : Hemoterm.Grapheme.continuesCluster t.pending c = true) :
    applyWrite adv t c =
      { paintText adv t t.clusterRow t.clusterCol (String.ofList (t.pending ++ [c])) with
        pending := t.pending ++ [c] } := by
  unfold applyWrite
  simp [h]

def runWrites (adv : Adversary) (t : Term) : List Char → Term
  | [] => t
  | c :: rest => runWrites adv (applyWrite adv t c) rest

theorem runWrites_nil (adv : Adversary) (t : Term) :
    runWrites adv t [] = t :=
  rfl

theorem runWrites_cons (adv : Adversary) (t : Term) (c : Char) (rest : List Char) :
    runWrites adv t (c :: rest) = runWrites adv (applyWrite adv t c) rest :=
  rfl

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

end Hemoterm
