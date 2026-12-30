import Hemoterm.Emit
import Hemoterm.Term
import Hemoterm.Proofs.Style

namespace Hemoterm

open Hemoterm.Grid
open Hemoterm.Style

theorem applySgr_nil (pen : Style) : applySgr pen [] = pen :=
  rfl

theorem applySgr_reset (pen : Style) : applySgr pen [0] = defaultStyle := by
  simp [applySgr]

theorem addedAttrs_bold : addedAttrs 0 boldBit = [1] := by
  simp [addedAttrs, attrTable, boldBit, dimBit, italicBit, underlineBit, reverseBit, strikeBit]

theorem sgrParams_bold :
    sgrParams defaultStyle (styled .default .default boldBit) = [1] := by
  simp [sgrParams, styled, defaultStyle, boldBit, lostAttr]
  exact addedAttrs_bold

theorem applySgr_bold :
    applySgr defaultStyle [1] = styled .default .default boldBit := by
  simp [applySgr, styled, defaultStyle, boldBit]

theorem styleTransition_bold :
    styleTransition defaultStyle (styled .default .default boldBit) = [.sgr [1]] := by
  have hne : (defaultStyle == styled .default .default boldBit) = false := by
    decide
  have hnd : (styled .default .default boldBit == defaultStyle) = false := by
    decide
  simp [styleTransition, hne, hnd, sgrParams_bold]

theorem motion_unknown (row col : Nat) :
    motion (.arbitrary 0) row col = [.cup row col] := by
  simp [motion]

theorem motion_same (row col : Nat) :
    motion (.known row col) row col = [] := by
  simp [motion]

theorem motion_cuf (row col d : Nat) (h : 0 < d) :
    motion (.known row col) row (col + d) = [.cuf d] := by
  have hne : (col == col + d) = false := by
    simp [BEq.beq]
    omega
  have hlt : col < col + d := Nat.lt_add_of_pos_right h
  have hrow : (row == row) = true := by
    simp
  simp [motion, hlt]
  omega

theorem clampIndex_lt (n max : Nat) (h : n < max) : clampIndex n max = n := by
  unfold clampIndex
  have hmax : max ≠ 0 := by omega
  simp [hmax]
  omega

theorem run_append (adv : Adversary) (t : Term) (left right : List Op) :
    Term.run adv t (left ++ right) = Term.run adv (Term.run adv t left) right := by
  induction left generalizing t with
  | nil => rfl
  | cons op rest ih =>
    simp [Term.run, ih]

def PosAgrees (tpos ppos : Pos) : Prop :=
  tpos = ppos ∨ ∃ r, ppos = .arbitrary r

theorem PosAgrees_eq {tpos ppos : Pos} (h : tpos = ppos) : PosAgrees tpos ppos :=
  Or.inl h

theorem PosAgrees_arbitrary {tpos : Pos} {r : Nat} : PosAgrees tpos (.arbitrary r) :=
  Or.inr ⟨r, rfl⟩

theorem motion_arbitrary (r row col : Nat) :
    motion (.arbitrary r) row col = [.cup row col] := by
  simp [motion]

theorem run_cup_irrel (adv : Adversary) (t : Term) (pos : Pos) (row col : Nat) :
    Term.run adv { t with pos := pos } [.cup row col] =
      Term.run adv t [.cup row col] := by
  simp [Term.run, Term.stepOp, applyOp, clearPending]

theorem run_cup_append_irrel (adv : Adversary) (t : Term) (pos : Pos) (row col : Nat)
    (rest : List Op) :
    Term.run adv { t with pos := pos } (.cup row col :: rest) =
      Term.run adv t (.cup row col :: rest) := by
  simp [Term.run, Term.stepOp, applyOp, clearPending]

theorem run_arbitrary_motion_irrel (adv : Adversary) (t : Term) (r row col : Nat)
    (rest : List Op) :
    Term.run adv t (motion (.arbitrary r) row col ++ rest) =
      Term.run adv { t with pos := .arbitrary r } (motion (.arbitrary r) row col ++ rest) := by
  rw [motion_arbitrary]
  exact (run_cup_append_irrel adv t (.arbitrary r) row col rest).symm

theorem run_cup (adv : Adversary) (t : Term) (row col : Nat)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols) :
    (Term.run adv t [.cup row col]).pos = .known row col := by
  simp [Term.run, Term.stepOp, applyOp, clampIndex_lt row _ hr, clampIndex_lt col _ hc,
    clearPending_pos]

theorem run_cuf (adv : Adversary) (t : Term) (row col n : Nat)
    (hp : t.pos = .known row col) (hc : col + n < t.grid.size.cols) :
    (Term.run adv t [.cuf n]).pos = .known row (col + n) := by
  simp [Term.run, Term.stepOp, applyOp, hp, clampIndex_lt (col + n) _ hc, clearPending_pos]

theorem motion_sound (adv : Adversary) (t : Term) (row col : Nat)
    (hr : row < t.grid.size.rows) (hc : col < t.grid.size.cols) :
    (Term.run adv t (motion t.pos row col)).pos = .known row col := by
  cases hp : t.pos with
  | arbitrary r =>
    simp [motion]
    exact run_cup adv t row col hr hc
  | known r c =>
    by_cases hsame : r = row ∧ c = col
    · have hm : motion (.known r c) row col = [] := by
        simp [motion, hsame.1, hsame.2]
      rw [hm]
      simp [Term.run, hp, hsame.1, hsame.2]
    · by_cases hfwd : r = row ∧ c < col
      · have hsum : c + (col - c) = col := Nat.add_sub_of_le (Nat.le_of_lt hfwd.2)
        have hm : motion (.known r c) row col = [.cuf (col - c)] := by
          simp [motion, hfwd.1, hfwd.2]
          exact Nat.ne_of_lt hfwd.2
        rw [hm]
        have := run_cuf adv t r c (col - c) hp (by simpa [hsum] using hc)
        simpa [hfwd.1, hsum] using this
      · have hm : motion (.known r c) row col = [.cup row col] := by
          simp [motion, hsame, hfwd]
        rw [hm]
        exact run_cup adv t row col hr hc

theorem run_sgrReset (adv : Adversary) (t : Term) :
    Term.run adv t [.sgrReset] =
      clearPending { t with pen := defaultStyle, step := t.step + 1 } := by
  simp [Term.run, Term.stepOp, applyOp, clearPending]

theorem run_sgr (adv : Adversary) (t : Term) (params : List Nat) :
    Term.run adv t [.sgr params] =
      clearPending { t with pen := applySgr t.pen params, step := t.step + 1 } := by
  simp [Term.run, Term.stepOp, applyOp, clearPending]

theorem run_styleTransition (adv : Adversary) (t : Term) (dst : Style)
    (hs : styleOk t.pen = true) (hd : styleOk dst = true) :
    (Term.run adv t (styleTransition t.pen dst)).pen = dst := by
  unfold styleTransition
  by_cases he : (t.pen == dst) = true
  · have : t.pen = dst := beq_eq he
    simp [Term.run, this]
  · have he' : (t.pen == dst) = false := by
      cases h : t.pen == dst <;> simp_all
    by_cases hdft : (dst == defaultStyle) = true
    · have hdd : dst = defaultStyle := beq_eq hdft
      simp [hdd]
      by_cases hp : t.pen = defaultStyle
      · simp [hp, Term.run]
      · simp [hp, run_sgrReset]
    · have hd' : (dst == defaultStyle) = false := by
        cases h : dst == defaultStyle <;> simp_all
      have hne : t.pen ≠ dst := by
        intro h
        simp [h] at he'
      have hnd : dst ≠ defaultStyle := by
        intro h
        simp [h] at hd'
      simp [hne, hnd]
      rw [run_sgr]
      exact sgrParams_sound t.pen dst hs hd he' hd'

end Hemoterm
