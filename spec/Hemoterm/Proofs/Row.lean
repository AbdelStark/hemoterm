import Hemoterm.Proofs.Paint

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

end Hemoterm


