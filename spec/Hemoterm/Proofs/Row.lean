import Hemoterm.Proofs.Cluster

namespace Hemoterm

open Hemoterm.Grid
open Hemoterm.Style
open Hemoterm.Width

theorem junkCell_kind (adv : Adversary) (tables : Tables) (step row col : Nat) :
    (junkCell adv tables step row col).2.kind = .narrow :=
  rfl

theorem junkCell_not_lead (adv : Adversary) (tables : Tables) (step row col : Nat) :
    (junkCell adv tables step row col).2.kind ≠ .lead := by
  simp [junkCell_kind]

theorem junkCell_not_tail (adv : Adversary) (tables : Tables) (step row col : Nat) :
    (junkCell adv tables step row col).2.kind ≠ .tail := by
  simp [junkCell_kind]

theorem damage_tables_grow (adv : Adversary) (tables : Tables) (row : Row) (step r c : Nat) :
    ∃ extra, (damage adv tables row step r c).1.styles = tables.styles ++ extra := by
  unfold damage
  split
  · exact internStyle_grow tables (adv.junk step r c).2
  · exact ⟨[], by simp⟩

theorem getCell_damage_eq (adv : Adversary) (tables : Tables) (row : Row)
    (step r c : Nat) (hc : c < row.length) :
    getCell (damage adv tables row step r c).2 c = (junkCell adv tables step r c).2 := by
  unfold damage
  simp [hc, getCell_setCell_eq]

def tablesAfterLeft (adv : Adversary) (tables : Tables) (row : Row) (step r c : Nat) : Tables :=
  if leftCut row c then (damage adv tables row step r (c - 1)).1 else tables

def rowAfterLeft (adv : Adversary) (tables : Tables) (row : Row) (step r c : Nat) : Row :=
  if leftCut row c then (damage adv tables row step r (c - 1)).2 else row

def rowAfterCuts (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width : Nat) : Row :=
  if rightCut row c width then
    (damage adv (tablesAfterLeft adv tables row step r c) (rowAfterLeft adv tables row step r c)
        step r (c + width)).2
  else rowAfterLeft adv tables row step r c

def writeAfter (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style i : Nat) : Cell :=
  if i = c then { glyph, style, kind := if width = 2 then .lead else .narrow }
  else if width = 2 && decide (i = c + 1) then { glyph := 0, style, kind := .tail }
  else if leftCut row c && decide (i + 1 = c) then (junkCell adv tables step r (c - 1)).2
  else if rightCut row c width && decide (i = c + width) then
    (junkCell adv (tablesAfterLeft adv tables row step r c) step r (c + width)).2
  else getCell row i

theorem rowAfterLeft_length (adv : Adversary) (tables : Tables) (row : Row) (step r c : Nat) :
    (rowAfterLeft adv tables row step r c).length = row.length := by
  unfold rowAfterLeft
  split
  · exact damage_length _ _ _ _ _ _
  · rfl

theorem rowAfterCuts_length (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width : Nat) :
    (rowAfterCuts adv tables row step r c width).length = row.length := by
  unfold rowAfterCuts
  split
  · simp [damage_length, rowAfterLeft_length]
  · exact rowAfterLeft_length _ _ _ _ _ _

theorem getCell_rowAfterCuts (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width i : Nat) (hi : i < row.length) :
    getCell (rowAfterCuts adv tables row step r c width) i =
      if leftCut row c && decide (i + 1 = c) then (junkCell adv tables step r (c - 1)).2
      else if rightCut row c width && decide (i = c + width) then
        (junkCell adv (tablesAfterLeft adv tables row step r c) step r (c + width)).2
      else getCell row i := by
  unfold rowAfterCuts rowAfterLeft tablesAfterLeft
  by_cases hL : leftCut row c = true
  · by_cases hR : rightCut row c width = true
    · simp [hL, hR]
      by_cases hiL : i + 1 = c
      · have hpos : c > 0 := ((leftCut_true row c).1 hL).1
        have hiEq : i = c - 1 := by omega
        have hne : i ≠ c + width := by omega
        rw [getCell_damage_ne adv (damage adv tables row step r (c - 1)).1
          (damage adv tables row step r (c - 1)).2 step r (c + width) i hne]
        have hc : c - 1 < row.length := by omega
        have hiEq : i = c - 1 := by omega
        rw [hiEq]
        have hadd : c - 1 + 1 = c := Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
        have hneR : c - 1 ≠ c + width := by omega
        simp [hadd]
        exact getCell_damage_eq adv tables row step r (c - 1) hc
      · by_cases hiR : i = c + width
        · subst hiR
          have hc : c + width < (damage adv tables row step r (c - 1)).2.length := by
            have := ((rightCut_true row c width).1 hR).1
            simpa [damage_length] using this
          have hneL : ¬ c + width + 1 = c := by omega
          simp [hneL]
          exact getCell_damage_eq adv (damage adv tables row step r (c - 1)).1
            (damage adv tables row step r (c - 1)).2 step r (c + width) hc
        · simp [hiL, hiR]
          have hneR : i ≠ c + width := hiR
          rw [getCell_damage_ne adv (damage adv tables row step r (c - 1)).1
            (damage adv tables row step r (c - 1)).2 step r (c + width) i hneR]
          have hpos : c > 0 := ((leftCut_true row c).1 hL).1
          have hneL : i ≠ c - 1 := by omega
          exact getCell_damage_ne adv tables row step r (c - 1) i hneL
    · simp [hL, hR]
      by_cases hiL : i + 1 = c
      · have hpos : c > 0 := ((leftCut_true row c).1 hL).1
        have hc : c - 1 < row.length := by omega
        have hiEq : i = c - 1 := by omega
        rw [hiEq]
        have hadd : c - 1 + 1 = c := Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
        simp [hadd]
        exact getCell_damage_eq adv tables row step r (c - 1) hc
      · have hpos : c > 0 := ((leftCut_true row c).1 hL).1
        have hneL : i ≠ c - 1 := by omega
        simp [hiL]
        exact getCell_damage_ne adv tables row step r (c - 1) i hneL
  · by_cases hR : rightCut row c width = true
    · simp [hL, hR]
      by_cases hiR : i = c + width
      · subst hiR
        have hc : c + width < row.length := ((rightCut_true row c width).1 hR).1
        simp
        exact getCell_damage_eq adv tables row step r (c + width) hc
      · simp [hiR]
        exact getCell_damage_ne adv tables row step r (c + width) i hiR
    · simp [hL, hR]

theorem writeRow_eq_cuts (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style : Nat) :
    (writeRow adv tables row step r c width glyph style).2 =
      let row := rowAfterCuts adv tables row step r c width
      let lead : Cell := { glyph, style, kind := if width = 2 then .lead else .narrow }
      let row := setCell row c lead
      if width = 2 then setCell row (c + 1) { glyph := 0, style, kind := .tail } else row := by
  unfold writeRow rowAfterCuts rowAfterLeft tablesAfterLeft leftCut rightCut
  by_cases hL : (decide (c > 0) && decide ((getCell row c).kind = .tail)) = true
  · by_cases hR :
        (decide (c + width < row.length) &&
          decide ((getCell row (c + width - 1)).kind = .lead)) = true
    · simp [hL, hR]
    · simp [hL, hR]
  · by_cases hR :
        (decide (c + width < row.length) &&
          decide ((getCell row (c + width - 1)).kind = .lead)) = true
    · simp [hL, hR]
    · simp [hL, hR]

theorem getCell_writeRow (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style i : Nat)
    (hi : i < row.length) (hw : width = 1 ∨ width = 2) (hfit : c + width ≤ row.length) :
    getCell (writeRow adv tables row step r c width glyph style).2 i =
      writeAfter adv tables row step r c width glyph style i := by
  have hcol : c < row.length := by omega
  have hlen : (rowAfterCuts adv tables row step r c width).length = row.length :=
    rowAfterCuts_length _ _ _ _ _ _ _
  rw [writeRow_eq_cuts]
  unfold writeAfter
  cases hw with
  | inl hw1 =>
    subst hw1
    simp
    by_cases hic : i = c
    · have : c < (rowAfterCuts adv tables row step r c 1).length := by simpa [hlen] using hcol
      simp [hic, getCell_setCell_eq _ _ _ this]
    · have hne : c ≠ i := Ne.symm hic
      simp [hic, getCell_setCell_ne _ c i _ hne]
      simpa [writeAfter, hic] using getCell_rowAfterCuts adv tables row step r c 1 i hi
  | inr hw2 =>
    subst hw2
    simp
    by_cases hic : i = c
    · have hneT : c + 1 ≠ c := by omega
      have : c < (rowAfterCuts adv tables row step r c 2).length := by simpa [hlen] using hcol
      simp [hic, getCell_setCell_ne _ (c + 1) c _ hneT, getCell_setCell_eq _ _ _ this]
    · by_cases hit : i = c + 1
      · have : c + 1 < (setCell (rowAfterCuts adv tables row step r c 2) c
            { glyph, style, kind := .lead }).length := by
          simp [setCell_length, hlen]
          omega
        simp [hit, getCell_setCell_eq _ _ _ this]
      · have hneC : c ≠ i := Ne.symm hic
        have hneT : c + 1 ≠ i := Ne.symm hit
        simp [hic, hit,
          getCell_setCell_ne _ (c + 1) i _ hneT,
          getCell_setCell_ne _ c i _ hneC]
        simpa [writeAfter, hic, hit] using getCell_rowAfterCuts adv tables row step r c 2 i hi

theorem writeAfter_eq_after_of_not_cut (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style i : Nat)
    (hic : i ≠ c)
    (hit : ¬ (width = 2 ∧ i = c + 1))
    (hiL : ¬ (leftCut row c = true ∧ i + 1 = c))
    (hiR : ¬ (rightCut row c width = true ∧ i = c + width)) :
    writeAfter adv tables row step r c width glyph style i = getCell row i ∧
      afterCell row c width glyph style i = getCell row i := by
  constructor
  · unfold writeAfter
    have htail : ¬ (width = 2 && decide (i = c + 1)) = true := by
      intro h
      simp [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hit h
    have hleft : ¬ (leftCut row c && decide (i + 1 = c)) = true := by
      intro h
      simp [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hiL h
    have hright : ¬ (rightCut row c width && decide (i = c + width)) = true := by
      intro h
      simp [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hiR h
    simp [hic, htail, hleft, hright]
  · exact after_keep row c width glyph style i hic hit hiL hiR

theorem writeAfter_at_col (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style : Nat) :
    writeAfter adv tables row step r c width glyph style c =
      { glyph, style, kind := if width = 2 then .lead else .narrow } := by
  simp [writeAfter]

theorem writeAfter_at_tail (adv : Adversary) (tables : Tables) (row : Row)
    (step r c glyph style : Nat) :
    writeAfter adv tables row step r c 2 glyph style (c + 1) =
      { glyph := 0, style, kind := .tail } := by
  simp [writeAfter]

theorem writeAfter_left (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style : Nat)
    (hpos : c > 0) (hcut : leftCut row c = true) :
    writeAfter adv tables row step r c width glyph style (c - 1) =
      (junkCell adv tables step r (c - 1)).2 := by
  have hne : c - 1 ≠ c := by omega
  have hadd : c - 1 + 1 = c := Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
  simp [writeAfter, hne, hcut, hadd]

theorem writeAfter_right (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style : Nat)
    (hw : width = 1 ∨ width = 2) (hcut : rightCut row c width = true) :
    writeAfter adv tables row step r c width glyph style (c + width) =
      (junkCell adv (tablesAfterLeft adv tables row step r c) step r (c + width)).2 := by
  have hne : c + width ≠ c := by
    cases hw <;> omega
  have htail : ¬ (width = 2 ∧ c + width = c + 1) := by
    cases hw <;> omega
  have hleft : ¬ (leftCut row c = true ∧ c + width + 1 = c) := by omega
  cases hw with
  | inl h1 =>
    subst h1
    simp [writeAfter, hcut]
    intro _ h
    omega
  | inr h2 =>
    subst h2
    simp [writeAfter, hcut]
    intro _ h
    omega

theorem writeAfter_kind (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style i : Nat) (hw : width = 1 ∨ width = 2) :
    (writeAfter adv tables row step r c width glyph style i).kind =
      (afterCell row c width glyph style i).kind := by
  by_cases hic : i = c
  · subst hic
    simp [writeAfter_at_col, after_at_col]
  · by_cases hit : width = 2 ∧ i = c + 1
    · have hi : i = c + 1 := hit.2
      subst hi
      simp [hit.1, writeAfter_at_tail, after_at_tail]
    · by_cases hiL : leftCut row c = true ∧ i + 1 = c
      · have hpos : c > 0 := ((leftCut_true row c).1 hiL.1).1
        have hi : i = c - 1 := by omega
        subst hi
        rw [writeAfter_left adv tables row step r c width glyph style hpos hiL.1]
        rw [after_left row c width glyph style hpos hiL.1]
        simp [junkCell_kind, blankCell]
      · by_cases hiR : rightCut row c width = true ∧ i = c + width
        · have hi : i = c + width := hiR.2
          subst hi
          rw [writeAfter_right adv tables row step r c width glyph style hw hiR.1]
          rw [after_right row c width glyph style hw hiR.1]
          simp [junkCell_kind, blankCell]
        · have hkeep := writeAfter_eq_after_of_not_cut adv tables row step r c width glyph style i
            hic hit hiL hiR
          simp [hkeep.1, hkeep.2]

theorem writeAfter_lead_style (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style i : Nat) (hw : width = 1 ∨ width = 2)
    (hk : (writeAfter adv tables row step r c width glyph style i).kind = .lead) :
    (writeAfter adv tables row step r c width glyph style i).style =
      (afterCell row c width glyph style i).style := by
  by_cases hic : i = c
  · subst hic
    simp [writeAfter_at_col, after_at_col]
  · by_cases hit : width = 2 ∧ i = c + 1
    · have hi : i = c + 1 := hit.2
      subst hi
      simp [hit.1, writeAfter_at_tail] at hk
    · by_cases hiL : leftCut row c = true ∧ i + 1 = c
      · have hpos : c > 0 := ((leftCut_true row c).1 hiL.1).1
        have hi : i = c - 1 := by omega
        subst hi
        rw [writeAfter_left adv tables row step r c width glyph style hpos hiL.1] at hk
        simp [junkCell_kind] at hk
      · by_cases hiR : rightCut row c width = true ∧ i = c + width
        · have hi : i = c + width := hiR.2
          subst hi
          rw [writeAfter_right adv tables row step r c width glyph style hw hiR.1] at hk
          simp [junkCell_kind] at hk
        · have hkeep := writeAfter_eq_after_of_not_cut adv tables row step r c width glyph style i
            hic hit hiL hiR
          simp [hkeep.1, hkeep.2]

theorem writeAfter_tail_eq (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style i : Nat) (hw : width = 1 ∨ width = 2)
    (hk : (writeAfter adv tables row step r c width glyph style i).kind = .tail) :
    writeAfter adv tables row step r c width glyph style i =
      afterCell row c width glyph style i := by
  by_cases hic : i = c
  · subst hic
    rw [writeAfter_at_col] at hk
    cases hw with
    | inl h1 => simp [h1] at hk
    | inr h2 => simp [h2] at hk
  · by_cases hit : width = 2 ∧ i = c + 1
    · have hi : i = c + 1 := hit.2
      subst hi
      simp [hit.1, writeAfter_at_tail, after_at_tail]
    · by_cases hiL : leftCut row c = true ∧ i + 1 = c
      · have hpos : c > 0 := ((leftCut_true row c).1 hiL.1).1
        have hi : i = c - 1 := by omega
        subst hi
        rw [writeAfter_left adv tables row step r c width glyph style hpos hiL.1] at hk
        simp [junkCell_kind] at hk
      · by_cases hiR : rightCut row c width = true ∧ i = c + width
        · have hi : i = c + width := hiR.2
          subst hi
          rw [writeAfter_right adv tables row step r c width glyph style hw hiR.1] at hk
          simp [junkCell_kind] at hk
        · have hkeep := writeAfter_eq_after_of_not_cut adv tables row step r c width glyph style i
            hic hit hiL hiR
          simp [hkeep.1, hkeep.2]

theorem writeRow_ok (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style : Nat)
    (hok : rowOk row = true) (hw : width = 1 ∨ width = 2)
    (hfit : c + width ≤ row.length) :
    rowOk (writeRow adv tables row step r c width glyph style).2 = true := by
  have hglyph := writeGlyph_ok row c width glyph style hok hw hfit
  have hlenW : (writeRow adv tables row step r c width glyph style).2.length = row.length :=
    writeRow_length adv tables row step r c width glyph style
  have hlenG : (writeGlyph row c width glyph style).length = row.length :=
    writeGlyph_length row c width glyph style
  unfold rowOk
  apply range_all
  intro i hi
  have hiR : i < row.length := by simpa [hlenW] using hi
  have hnew := getCell_writeRow adv tables row step r c width glyph style i hiR hw hfit
  have hold := getCell_after row c width glyph style i hiR hw hfit
  have hkind :
      (getCell (writeRow adv tables row step r c width glyph style).2 i).kind =
        (getCell (writeGlyph row c width glyph style) i).kind := by
    rw [hnew, hold]
    exact writeAfter_kind adv tables row step r c width glyph style i hw
  unfold cellPairOk
  rw [hnew]
  cases hk : (writeAfter adv tables row step r c width glyph style i).kind with
  | lead =>
    have hkG : (getCell (writeGlyph row c width glyph style) i).kind = .lead := by
      have := hkind
      rw [hnew] at this
      simpa [hk] using this.symm
    have hlead := rowOk_lead (writeGlyph row c width glyph style) i hglyph
      (by simpa [hlenG] using hiR) hkG
    have hnext : i + 1 < row.length := by simpa [hlenG] using hlead.1
    have htailW := getCell_writeRow adv tables row step r c width glyph style (i + 1) hnext hw hfit
    have htailG := getCell_after row c width glyph style (i + 1) hnext hw hfit
    have hkT : (writeAfter adv tables row step r c width glyph style (i + 1)).kind = .tail := by
      have hkN := writeAfter_kind adv tables row step r c width glyph style (i + 1) hw
      have : (getCell (writeGlyph row c width glyph style) (i + 1)).kind = .tail := hlead.2.1
      rw [htailG] at this
      simpa [hkN] using this
    have heq := writeAfter_tail_eq adv tables row step r c width glyph style (i + 1) hw hkT
    have hstyle := writeAfter_lead_style adv tables row step r c width glyph style i hw hk
    simp
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simpa [hlenW] using hnext
    · rw [htailW]
      exact hkT
    · rw [htailW, heq, ← htailG]
      exact hlead.2.2.1
    · rw [htailW, heq, ← htailG, hstyle, ← hold]
      exact hlead.2.2.2
  | tail =>
    have hkG : (getCell (writeGlyph row c width glyph style) i).kind = .tail := by
      have := hkind
      rw [hnew] at this
      simpa [hk] using this.symm
    have htail := rowOk_tail (writeGlyph row c width glyph style) i hglyph
      (by simpa [hlenG] using hiR) hkG
    have hiL : i - 1 < row.length := by omega
    have hprevW := getCell_writeRow adv tables row step r c width glyph style (i - 1) hiL hw hfit
    have hprevG := getCell_after row c width glyph style (i - 1) hiL hw hfit
    simp
    refine ⟨htail.1, ?_⟩
    rw [hprevW]
    have hkN := writeAfter_kind adv tables row step r c width glyph style (i - 1) hw
    have : (getCell (writeGlyph row c width glyph style) (i - 1)).kind = .lead := htail.2
    rw [hprevG] at this
    simpa [hkN] using this
  | narrow =>
    have hkG : (getCell (writeGlyph row c width glyph style) i).kind = .narrow := by
      have := hkind
      rw [hnew] at this
      simpa [hk] using this.symm
    have hn := rowOk_narrow (writeGlyph row c width glyph style) i hglyph
      (by simpa [hlenG] using hiR) hkG
    simp
    constructor
    · by_cases hz : i = 0
      · exact Or.inl hz
      · refine Or.inr ?_
        have hnl : (getCell (writeGlyph row c width glyph style) (i - 1)).kind ≠ .lead := by
          cases hn.1 with
          | inl h0 => cases hz h0
          | inr h => exact h
        have hiL : i - 1 < row.length := by omega
        have hprevW := getCell_writeRow adv tables row step r c width glyph style (i - 1) hiL hw hfit
        have hprevG := getCell_after row c width glyph style (i - 1) hiL hw hfit
        rw [hprevW]
        intro hlead
        apply hnl
        have hkN := writeAfter_kind adv tables row step r c width glyph style (i - 1) hw
        rw [hprevG, ← hkN]
        exact hlead
    · by_cases hlast : i + 1 = row.length
      · exact Or.inl (by simpa [hlenW] using hlast)
      · refine Or.inr ?_
        have hnt : (getCell (writeGlyph row c width glyph style) (i + 1)).kind ≠ .tail := by
          cases hn.2 with
          | inl h0 =>
            have : i + 1 = row.length := by simpa [hlenG] using h0
            cases hlast this
          | inr h => exact h
        have hnext : i + 1 < row.length :=
          Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hiR) hlast
        have hnxtW := getCell_writeRow adv tables row step r c width glyph style (i + 1) hnext hw hfit
        have hnxtG := getCell_after row c width glyph style (i + 1) hnext hw hfit
        rw [hnxtW]
        intro htail
        apply hnt
        have hkN := writeAfter_kind adv tables row step r c width glyph style (i + 1) hw
        rw [hnxtG, ← hkN]
        exact htail

theorem rowOk_of_wf (tables : Tables) (grid : Grid) (row : Nat)
    (hwf : Grid.wf tables grid = true) (hr : row < grid.size.rows) :
    rowOk (grid.cells.getD row []) = true := by
  have hp := wf_unpack tables grid hwf
  have hlen : grid.cells.length = grid.size.rows := hp.2.2.2.2.1
  have hrowlt : row < grid.cells.length := by omega
  have hmem : grid.cells[row] ∈ grid.cells := List.getElem_mem hrowlt
  have hrow := hp.2.2.2.2.2.1 _ hmem
  simpa [List.getD, hrowlt] using hrow.2.1

theorem paintCell_rowOk (t : Term) (row col width glyph styleIx : Nat) (adv : Adversary)
    (hok : rowOk (t.grid.cells.getD row []) = true)
    (hw : width = 1 ∨ width = 2)
    (hfit : col + width ≤ (t.grid.cells.getD row []).length) :
    rowOk ((paintCell t row col width glyph styleIx adv).grid.cells.getD row []) = true := by
  have hne : t.grid.cells.getD row [] ≠ [] := by
    intro hempty
    rw [hempty] at hfit
    cases hw with
    | inl h1 => simp at hfit; omega
    | inr h2 => simp at hfit; omega
  rw [paintCell_row t row col width glyph styleIx adv hne hfit]
  exact writeRow_ok adv t.tables (t.grid.cells.getD row []) t.step row col width glyph styleIx
    hok hw hfit

theorem run_write_pen (adv : Adversary) (t : Term) (c : Char) :
    (Term.run adv t [.write c]).pen = t.pen := by
  simp [run_write, applyWrite_pen]

theorem run_writes_pen (adv : Adversary) (t : Term) (chars : List Char) :
    (Term.run adv t (chars.map Op.write)).pen = t.pen := by
  induction chars generalizing t with
  | nil => rfl
  | cons c rest ih =>
    simp [Term.run, Term.stepOp, applyOp]
    have := ih (t.stepOp adv (.write c))
    simpa [Term.stepOp, applyOp, applyWrite_pen] using this

theorem styleAt_ok (tables : Tables) (ix : Nat)
    (hs : stylesOk tables = true) (hi : ix < tables.styles.length) :
    styleOk (styleAt tables ix) = true :=
  stylesOk_at tables ix hs hi

theorem rowPaint_style_ok (tables : Tables) (next : Grid) (row col : Nat)
    (hwf : Grid.wf tables next = true) (hs : stylesOk tables = true)
    (hr : row < next.size.rows) (hc : col < next.size.cols)
    (htail : (cellAt next row col).kind ≠ .tail) :
    styleOk (styleAt tables (cellAt next row col).style) = true :=
  styleAt_ok tables _ hs (cell_style_lt tables next row col hwf hr hc htail)

theorem intern_paint_style (tables : Tables) (next : Grid) (row col : Nat)
    (hc : stylesCanonical tables = true)
    (hwf : Grid.wf tables next = true)
    (hr : row < next.size.rows) (hcol : col < next.size.cols)
    (htail : (cellAt next row col).kind ≠ .tail) :
    internStyle tables (styleAt tables (cellAt next row col).style) =
      (tables, (cellAt next row col).style) := by
  have hi := cell_style_lt tables next row col hwf hr hcol htail
  have h1 := internStyle_canonical_tables tables (cellAt next row col).style hc hi
  have h2 := internStyle_canonical tables (cellAt next row col).style hc hi
  exact Prod.ext h1 h2

theorem intern_paint_style_grown (base grown : Tables) (next : Grid) (row col : Nat)
    (hp : tablesPrefix base grown)
    (hc : stylesCanonical base = true)
    (hwf : Grid.wf base next = true)
    (hr : row < next.size.rows) (hcol : col < next.size.cols)
    (htail : (cellAt next row col).kind ≠ .tail) :
    internStyle grown (styleAt base (cellAt next row col).style) =
      (grown, (cellAt next row col).style) :=
  internStyle_prefix base grown (cellAt next row col).style hp hc
    (cell_style_lt base next row col hwf hr hcol htail)

theorem lead_fits (tables : Tables) (grid : Grid) (row col : Nat)
    (hwf : Grid.wf tables grid = true) (hr : row < grid.size.rows) (hc : col < grid.size.cols)
    (hk : (cellAt grid row col).kind = .lead) :
    col + 1 < grid.size.cols := by
  have hok := rowOk_of_wf tables grid row hwf hr
  have hlen := cells_getD_wf tables grid row hwf hr
  have hlead := rowOk_lead (grid.cells.getD row []) col hok (by rw [hlen]; exact hc)
    (by simpa [cellAt] using hk)
  rw [← hlen]
  exact hlead.1

theorem rowPaint_after_move (adv : Adversary) (t : Term)
    (row col : Nat)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols) :
    let moved := Term.run adv t (motion t.pos row col)
    moved.pos = .known row col ∧ moved.grid = t.grid ∧ moved.tables = t.tables ∧
      moved.pen = t.pen := by
  refine ⟨run_motion_known adv t row col hr hc, run_motion_grid adv t row col, ?_, ?_⟩
  · exact run_tables_motion adv t _ (motion_ops t.pos row col)
  · exact run_pen_move adv t _ (motion_move t.pos row col)

theorem rowPaint_after_style (adv : Adversary) (t : Term) (dst : Style)
    (hs : styleOk t.pen = true) (hd : styleOk dst = true) :
    let styled := Term.run adv t (styleTransition t.pen dst)
    styled.pen = dst ∧ styled.grid = t.grid ∧ styled.tables = t.tables ∧ styled.pos = t.pos := by
  refine ⟨run_styleTransition adv t dst hs hd, run_style_grid adv t dst, ?_, ?_⟩
  · exact run_tables_motion adv t _ (styleTransition_ops t.pen dst)
  · exact run_pos_style adv t _ (styleTransition_styleOps t.pen dst)

theorem cellWidth_of_kind (cell : Cell) :
    cellWidth cell = if cell.kind = .lead then 2 else 1 := by
  simp [cellWidth]

theorem rowPaint_cell (adv : Adversary) (t : Term) (tables : Tables) (next : Grid)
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
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hsafe : unsafeScalar (Char.ofNat (cellAt next row col).glyph) = false)
    (hready : pendingReady tables t next row col) :
    let cell := cellAt next row col
    let ch := Char.ofNat cell.glyph
    let moved := Term.run adv t (motion t.pos row col)
    let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
    getCell ((applyWrite adv ready ch).grid.cells.getD row []) col =
      { glyph := cell.glyph, style := cell.style,
        kind := if cellWidth cell = 2 then .lead else .narrow } := by
  let cell := cellAt next row col
  let ch := Char.ofNat cell.glyph
  let moved := Term.run adv t (motion t.pos row col)
  let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
  have hrT : row < t.grid.size.rows := by
    rw [hsize]
    exact hr
  have hcT : col < t.grid.size.cols := by
    rw [hsize]
    exact hc
  have hmovePos : moved.pos = .known row col :=
    run_motion_known adv t row col hrT hcT
  have hmoveGrid : moved.grid = t.grid := run_motion_grid adv t row col
  have hmoveTables : moved.tables = t.tables :=
    run_tables_motion adv t _ (motion_ops t.pos row col)
  have hmovePen : moved.pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  have hdst := rowPaint_style_ok tables next row col hn hstyles hr hc htail
  have hstylePen : ready.pen = styleAt tables cell.style :=
    run_styleTransition adv moved _ (by simpa [hmovePen] using hpen) hdst
  have hstyleGrid : ready.grid = moved.grid := run_style_grid adv moved _
  have hstyleTables : ready.tables = moved.tables :=
    run_tables_motion adv moved _ (styleTransition_ops moved.pen _)
  have hstylePos : ready.pos = moved.pos :=
    run_pos_style adv moved _ (styleTransition_styleOps moved.pen _)
  have hreadyPos : ready.pos = .known row col := by
    rw [hstylePos, hmovePos]
  have hreadyGrid : ready.grid = t.grid := by
    rw [hstyleGrid, hmoveGrid]
  have hreadyTables : ready.tables = t.tables := by
    rw [hstyleTables, hmoveTables]
  have hreadyPen : ready.pen = styleAt tables cell.style := hstylePen
  have hwidth := cellWidthOk_scalar cell hpaint htail
  have hnorm : normalize (String.singleton ch) = String.singleton ch :=
    normalize_scalar ch hsafe hwidth.2.2.1
  have hput : putWidth (String.singleton ch) = cellWidth cell := by
    have := hwidth.2.2.2
    rwa [hnorm] at this
  have hwide : ¬ (putWidth (String.singleton ch) = 2 ∧ col + 1 ≥ t.grid.size.cols) := by
    intro h
    have hlead : cell.kind = .lead := by
      have hw2 : cellWidth cell = 2 := by
        rw [← hput]
        exact h.1
      simp [cellWidth] at hw2
      cases hk : cell.kind with
      | tail => cases htail hk
      | narrow => simp [hk] at hw2
      | lead => rfl
    have hfit := lead_fits tables next row col hn hr hc hlead
    have : col + 1 < t.grid.size.cols := by
      rw [hsize]
      exact hfit
    omega
  have hrR : row < ready.grid.size.rows := by
    rw [hreadyGrid]
    exact hrT
  have hcR : col < ready.grid.size.cols := by
    rw [hreadyGrid]
    exact hcT
  have hwideR : ¬ (putWidth (String.singleton ch) = 2 ∧ col + 1 ≥ ready.grid.size.cols) := by
    simpa [hreadyGrid] using hwide
  have hcont :=
    ready_no_continue adv t row col (styleAt tables cell.style) ch
      (by
        have hpend := pendingReady_hpend tables t next row col hready hc htail
        have hlead := cellLead_of_widthOk tables (cellAt next row col) hpaint htail
        simpa [hlead, ch] using hpend)
  have hcell := applyWrite_known_cell adv ready row col ch hreadyPos hrR hcR
    (by simpa [hreadyGrid] using hne)
    (by
      rw [hreadyGrid]
      exact hlen)
    hsafe hwidth.2.2.1 hwideR hcont
  have hglyph : ch.toNat = cell.glyph := char_ofNat_glyph cell hwidth.2.1
  have hintern := intern_paint_style_grown tables t.tables next row col htables hcanon hn hr hc htail
  rw [hreadyTables, hreadyPen, hintern] at hcell
  rw [hglyph, hput] at hcell
  simpa [hreadyGrid] using hcell

theorem rowPaint_ops_ready (tables : Tables) (pen : Pen) (next : Grid) (row col : Nat) :
    (rowPaint tables pen next row col).ops.drop pen.ops.length =
      motion pen.pos row col ++
        styleTransition pen.style (styleAt tables (cellAt next row col).style) ++
        (glyphChars tables (cellAt next row col).glyph).map Op.write :=
  rowPaint_newOps tables pen next row col

theorem rowPaint_run (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen) (next : Grid)
    (row col : Nat)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos) :
    Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length) =
      Term.run adv
        (Term.run adv
          (Term.run adv t (motion t.pos row col))
          (styleTransition t.pen (styleAt tables (cellAt next row col).style)))
        ((glyphChars tables (cellAt next row col).glyph).map Op.write) := by
  rw [rowPaint_ops_ready tables pen next row col, hpos, hpen]
  simp [run_append]

theorem rowPaint_ops_ready_scalar (tables : Tables) (pen : Pen) (next : Grid) (row col : Nat)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail) :
    (rowPaint tables pen next row col).ops.drop pen.ops.length =
      motion pen.pos row col ++
        styleTransition pen.style (styleAt tables (cellAt next row col).style) ++
        [.write (Char.ofNat (cellAt next row col).glyph)] := by
  have hscalar := (cellWidthOk_scalar (cellAt next row col) hpaint htail).1
  rw [rowPaint_ops_ready, glyphChars_scalar tables (cellAt next row col) hscalar]
  simp

theorem rowPaint_run_scalar (adv : Adversary) (t : Term) (tables : Tables) (pen : Pen) (next : Grid)
    (row col : Nat)
    (hpen : t.pen = pen.style) (hpos : t.pos = pen.pos)
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail) :
    Term.run adv t ((rowPaint tables pen next row col).ops.drop pen.ops.length) =
      Term.run adv
        (Term.run adv
          (Term.run adv t (motion t.pos row col))
          (styleTransition t.pen (styleAt tables (cellAt next row col).style)))
        [.write (Char.ofNat (cellAt next row col).glyph)] := by
  have hscalar := (cellWidthOk_scalar (cellAt next row col) hpaint htail).1
  rw [rowPaint_run adv t tables pen next row col hpen hpos,
    glyphChars_scalar tables (cellAt next row col) hscalar]
  simp

theorem rowPaint_kind (cell : Cell) (hpaint : cellWidthOk cell = true) (htail : cell.kind ≠ .tail) :
    (if cellWidth cell = 2 then Kind.lead else Kind.narrow) = cell.kind := by
  have hput := (cellWidthOk_scalar cell hpaint htail).2.2.2
  cases hk : cell.kind with
  | tail => cases htail hk
  | lead => simp [cellWidth, hk]
  | narrow => simp [cellWidth, hk]

theorem rowPaint_cell_eq (adv : Adversary) (t : Term) (tables : Tables) (next : Grid)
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
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (htail : (cellAt next row col).kind ≠ .tail)
    (hsafe : unsafeScalar (Char.ofNat (cellAt next row col).glyph) = false)
    (hready : pendingReady tables t next row col) :
    let cell := cellAt next row col
    let moved := Term.run adv t (motion t.pos row col)
    let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
    getCell ((applyWrite adv ready (Char.ofNat cell.glyph)).grid.cells.getD row []) col = cell := by
  have hcell := rowPaint_cell adv t tables next row col htables hcanon hstyles hpen hn hsize
    hr hc hne hlen hpaint htail hsafe hready
  have hkind := rowPaint_kind (cellAt next row col) hpaint htail
  cases h : cellAt next row col with
  | mk glyph style kind =>
    simp [h] at hcell hkind ⊢
    rw [hcell, hkind]

theorem rowPaint_tail_eq (adv : Adversary) (t : Term) (tables : Tables) (next : Grid)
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
    (hpaint : cellWidthOk (cellAt next row col) = true)
    (hlead : (cellAt next row col).kind = .lead)
    (hsafe : unsafeScalar (Char.ofNat (cellAt next row col).glyph) = false)
    (hready : pendingReady tables t next row col) :
    let cell := cellAt next row col
    let moved := Term.run adv t (motion t.pos row col)
    let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
    getCell ((applyWrite adv ready (Char.ofNat cell.glyph)).grid.cells.getD row []) (col + 1) =
      cellAt next row (col + 1) := by
  let cell := cellAt next row col
  let ch := Char.ofNat cell.glyph
  let moved := Term.run adv t (motion t.pos row col)
  let ready := Term.run adv moved (styleTransition moved.pen (styleAt tables cell.style))
  have htail : cell.kind ≠ .tail := by
    simp [cell, hlead]
  have hrT : row < t.grid.size.rows := by
    rw [hsize]
    exact hr
  have hfit := lead_fits tables next row col hn hr hc hlead
  have hc1 : col + 1 < t.grid.size.cols := by
    rw [hsize]
    exact hfit
  have hmovePos : moved.pos = .known row col :=
    run_motion_known adv t row col hrT (by
      rw [hsize]
      exact hc)
  have hmoveGrid : moved.grid = t.grid := run_motion_grid adv t row col
  have hmoveTables : moved.tables = t.tables :=
    run_tables_motion adv t _ (motion_ops t.pos row col)
  have hmovePen : moved.pen = t.pen :=
    run_pen_move adv t _ (motion_move t.pos row col)
  have hdst := rowPaint_style_ok tables next row col hn hstyles hr hc htail
  have hstylePen : ready.pen = styleAt tables cell.style :=
    run_styleTransition adv moved _ (by simpa [hmovePen] using hpen) hdst
  have hstyleGrid : ready.grid = moved.grid := run_style_grid adv moved _
  have hstyleTables : ready.tables = moved.tables :=
    run_tables_motion adv moved _ (styleTransition_ops moved.pen _)
  have hstylePos : ready.pos = moved.pos :=
    run_pos_style adv moved _ (styleTransition_styleOps moved.pen _)
  have hreadyPos : ready.pos = .known row col := by
    rw [hstylePos, hmovePos]
  have hreadyGrid : ready.grid = t.grid := by
    rw [hstyleGrid, hmoveGrid]
  have hreadyTables : ready.tables = t.tables := by
    rw [hstyleTables, hmoveTables]
  have hreadyPen : ready.pen = styleAt tables cell.style := hstylePen
  have hwidth := cellWidthOk_scalar cell hpaint htail
  have hnorm : normalize (String.singleton ch) = String.singleton ch :=
    normalize_scalar ch hsafe hwidth.2.2.1
  have hput : putWidth (String.singleton ch) = 2 := by
    have := hwidth.2.2.2
    rw [hnorm] at this
    have hk : cell.kind = .lead := by simpa [cell] using hlead
    simpa [cellWidth, hk] using this
  have hrR : row < ready.grid.size.rows := by
    rw [hreadyGrid]
    exact hrT
  have hcR : col + 1 < ready.grid.size.cols := by
    rw [hreadyGrid]
    exact hc1
  have hcont :=
    ready_no_continue adv t row col (styleAt tables cell.style) ch
      (by
        have hpend := pendingReady_hpend tables t next row col hready hc htail
        have hlead := cellLead_of_widthOk tables (cellAt next row col) hpaint htail
        simpa [hlead, ch] using hpend)
  have htailW := applyWrite_known_tail adv ready row col ch hreadyPos hrR hcR
    (by simpa [hreadyGrid] using hne)
    (by
      rw [hreadyGrid]
      exact hlen)
    hsafe hwidth.2.2.1 hput hcont
  have hintern := intern_paint_style_grown tables t.tables next row col htables hcanon hn hr hc htail
  have hnextTail := rowOk_lead (next.cells.getD row []) col
    (rowOk_of_wf tables next row hn hr)
    (by
      have := cells_getD_wf tables next row hn hr
      rw [this]
      exact hc)
    (by simpa [cellAt] using hlead)
  rw [hreadyTables, hreadyPen, hintern] at htailW
  have hgoal :
      getCell ((applyWrite adv ready ch).grid.cells.getD row []) (col + 1) =
        { glyph := 0, style := cell.style, kind := .tail } := by
    simpa [hreadyGrid] using htailW
  have hnext :
      cellAt next row (col + 1) = { glyph := 0, style := cell.style, kind := .tail } := by
    cases hcell : cellAt next row (col + 1) with
    | mk glyph style kind =>
      have hget : cellAt next row (col + 1) =
          getCell (next.cells.getD row []) (col + 1) := rfl
      have hk : kind = .tail := by
        have := hnextTail.2.1
        rw [← hget, hcell] at this
        exact this
      have hg : glyph = 0 := by
        have := hnextTail.2.2.1
        rw [← hget, hcell] at this
        exact this
      have hs : style = cell.style := by
        have := hnextTail.2.2.2
        have hleadCell : getCell (next.cells.getD row []) col = cell := rfl
        rw [← hget, hcell, hleadCell] at this
        exact this
      simp [hk, hg, hs]
  change getCell ((applyWrite adv ready ch).grid.cells.getD row []) (col + 1) =
    cellAt next row (col + 1)
  rw [hgoal, hnext]

theorem writeAfter_keep (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style i : Nat)
    (hic : i ≠ c)
    (hit : ¬ (width = 2 ∧ i = c + 1))
    (hiL : ¬ (leftCut row c = true ∧ i + 1 = c))
    (hiR : ¬ (rightCut row c width = true ∧ i = c + width)) :
    writeAfter adv tables row step r c width glyph style i = getCell row i :=
  (writeAfter_eq_after_of_not_cut adv tables row step r c width glyph style i hic hit hiL hiR).1

theorem getCell_writeRow_keep (adv : Adversary) (tables : Tables) (row : Row)
    (step r c width glyph style i : Nat)
    (hi : i < row.length) (hw : width = 1 ∨ width = 2) (hfit : c + width ≤ row.length)
    (hic : i ≠ c)
    (hit : ¬ (width = 2 ∧ i = c + 1))
    (hiL : ¬ (leftCut row c = true ∧ i + 1 = c))
    (hiR : ¬ (rightCut row c width = true ∧ i = c + width)) :
    getCell (writeRow adv tables row step r c width glyph style).2 i = getCell row i := by
  rw [getCell_writeRow adv tables row step r c width glyph style i hi hw hfit]
  exact writeAfter_keep adv tables row step r c width glyph style i hic hit hiL hiR

theorem leftCut_of_not_tail (row : Row) (col : Nat)
    (h : (getCell row col).kind ≠ .tail) :
    leftCut row col = false := by
  cases hL : leftCut row col with
  | false => rfl
  | true =>
    have := (leftCut_true row col).mp hL
    exact (h this.2).elim

theorem rightCut_of_not_lead (row : Row) (col width : Nat)
    (h : (getCell row (col + width - 1)).kind ≠ .lead) :
    rightCut row col width = false := by
  cases hR : rightCut row col width with
  | false => rfl
  | true =>
    have := (rightCut_true row col width).mp hR
    exact (h this.2).elim

def clusterKeep (row : Row) (col width i : Nat) : Prop :=
  i ≠ col ∧
    ¬ (width = 2 ∧ i = col + 1) ∧
      ¬ (leftCut row col = true ∧ i + 1 = col) ∧
        ¬ (rightCut row col width = true ∧ i = col + width)

theorem paintText_rowOk (adv : Adversary) (t : Term) (row col : Nat) (text : String)
    (hnorm : normalize text = text)
    (hok : rowOk (t.grid.cells.getD row []) = true)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hfit : col + putWidth text ≤ t.grid.size.cols) :
    rowOk ((paintText adv t row col text).grid.cells.getD row []) = true := by
  have hwidth : putWidth text = 1 ∨ putWidth text = 2 := putWidth_one_or_two text
  have hfitRow : col + putWidth text ≤ (t.grid.cells.getD row []).length := by
    rw [hlen]
    exact hfit
  rw [paintText_writeRow adv t row col text hnorm hne hlen hfit]
  exact writeRow_ok adv (internCluster (internStyle t.tables t.pen).1 text).1
    (t.grid.cells.getD row []) t.step row col (putWidth text)
    (internCluster (internStyle t.tables t.pen).1 text).2
    (internStyle t.tables t.pen).2 hok hwidth hfitRow

theorem paintText_right_narrow (adv : Adversary) (t : Term) (row col : Nat) (text : String)
    (hnorm : normalize text = text)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hfit : col + putWidth text ≤ t.grid.size.cols)
    (hcut : rightCut (t.grid.cells.getD row []) col (putWidth text) = true) :
    (getCell ((paintText adv t row col text).grid.cells.getD row [])
        (col + putWidth text)).kind = .narrow := by
  have hwidth : putWidth text = 1 ∨ putWidth text = 2 := putWidth_one_or_two text
  have hfitRow : col + putWidth text ≤ (t.grid.cells.getD row []).length := by
    rw [hlen]
    exact hfit
  have hi : col + putWidth text < (t.grid.cells.getD row []).length :=
    (rightCut_true _ _ _).mp hcut |>.1
  rw [paintText_writeRow adv t row col text hnorm hne hlen hfit]
  rw [getCell_writeRow adv (internCluster (internStyle t.tables t.pen).1 text).1
    (t.grid.cells.getD row []) t.step row col (putWidth text)
    (internCluster (internStyle t.tables t.pen).1 text).2
    (internStyle t.tables t.pen).2 (col + putWidth text) hi hwidth hfitRow]
  rw [writeAfter_right adv _ _ t.step row col (putWidth text) _ _ hwidth hcut]
  exact junkCell_kind _ _ _ _ _

theorem paintText_keep (adv : Adversary) (t : Term) (row col : Nat) (text : String) (i : Nat)
    (hnorm : normalize text = text)
    (hne : t.grid.cells.getD row [] ≠ [])
    (hlen : (t.grid.cells.getD row []).length = t.grid.size.cols)
    (hfit : col + putWidth text ≤ t.grid.size.cols)
    (hi : i < (t.grid.cells.getD row []).length)
    (hic : i ≠ col)
    (hit : ¬ (putWidth text = 2 ∧ i = col + 1))
    (hiL : ¬ (leftCut (t.grid.cells.getD row []) col = true ∧ i + 1 = col))
    (hiR : ¬ (rightCut (t.grid.cells.getD row []) col (putWidth text) = true ∧
      i = col + putWidth text)) :
    getCell ((paintText adv t row col text).grid.cells.getD row []) i =
      getCell (t.grid.cells.getD row []) i := by
  have hwidth : putWidth text = 1 ∨ putWidth text = 2 := putWidth_one_or_two text
  have hfitRow : col + putWidth text ≤ (t.grid.cells.getD row []).length := by
    rw [hlen]
    exact hfit
  rw [paintText_writeRow adv t row col text hnorm hne hlen hfit]
  exact getCell_writeRow_keep adv (internCluster (internStyle t.tables t.pen).1 text).1
    (t.grid.cells.getD row []) t.step row col (putWidth text)
    (internCluster (internStyle t.tables t.pen).1 text).2
    (internStyle t.tables t.pen).2 i hi hwidth hfitRow hic hit hiL hiR

end Hemoterm









