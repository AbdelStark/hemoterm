/-! Feasibility proofs for RFC-0003, RFC-0007 and RFC-0008. No Mathlib. -/

namespace Grid
inductive Cell (S : Type) | narrow (g : Nat) (s : S) | lead (g : Nat) (s : S) | tail
  deriving DecidableEq
variable {S : Type} [DecidableEq S]
abbrev Row (S : Type) := Nat → Cell S

def Cell.isLead : Cell S → Prop | .lead .. => True | _ => False
instance (c : Cell S) : Decidable c.isLead := by cases c <;> simp [Cell.isLead] <;> infer_instance

/-- A tail follows a lead, and a lead is followed by a tail. -/
structure WF (r : Row S) : Prop where
  zero : r 0 ≠ .tail
  pair : ∀ c, (r c).isLead ↔ r (c + 1) = .tail

/-- Printing over half of a wide glyph destroys the other half. What the terminal leaves there is
`junk`, which is arbitrary except that it is a narrow cell. -/
def put (junk : Nat → Nat × S) (t : Row S) (c : Nat) (x : Cell S) : Row S :=
  let w := if x.isLead then 2 else 1
  fun j =>
    if j = c then x
    else if j = c + 1 ∧ x.isLead then .tail
    else if j + 1 = c ∧ t c = .tail then .narrow (junk j).1 (junk j).2
    else if j = c + w ∧ t j = .tail then .narrow (junk j).1 (junk j).2
    else t j

/-- One column of the renderer: skip equal cells and tails, print the rest. -/
def step (junk : Nat → Nat × S) (prev next t : Row S) (c : Nat) : Row S :=
  if next c = prev c ∨ next c = .tail then t else put junk t c (next c)

def paint (junk : Nat → Nat × S) (prev next : Row S) : Nat → Row S
  | 0 => prev
  | n + 1 => step junk prev next (paint junk prev next n) n

theorem put_wf (junk : Nat → Nat × S) (t : Row S) (c : Nat) (x : Cell S) (h : WF t) (hx : x ≠ .tail) :
    WF (put junk t c x) := by
  have hp := h.pair
  constructor
  · unfold put; have := h.zero
    by_cases hc : 0 = c
    · simp [hc, hx]
    · simp [hc]; split <;> simp_all
  · intro j
    have h1 := hp j; have h2 := hp c; have h3 := hp (c+1)
    have h4 : ∀ k, k + 1 = c → ((t k).isLead ↔ t c = .tail) := by intro k hk; rw [← hk]; exact hp k
    unfold put
    cases x with
    | tail => exact absurd rfl hx
    | narrow g s =>
      simp only [Cell.isLead]
      grind [Cell.isLead]
    | lead g s =>
      simp only [Cell.isLead]
      grind [Cell.isLead]

structure Inv (prev next t : Row S) (k : Nat) : Prop where
  wf   : WF t
  done : ∀ j, j < k → t j = next j
  rest : ∀ j, k ≤ j → prev j = next j → t j = next j

theorem step_inv (junk : Nat → Nat × S) (prev next t : Row S) (k : Nat) (hp : WF prev) (hn : WF next)
    (h : Inv prev next t k) : Inv prev next (step junk prev next t k) (k + 1) := by
  obtain ⟨wf, done, rest⟩ := h
  unfold step
  split
  · rename_i hs
    refine ⟨wf, ?_, fun j hj => rest j (by omega)⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact done j h
    · rcases hs with h | h
      · exact rest j (Nat.le_refl _) h.symm
      · cases j with
        | zero => exact absurd h hn.zero
        | succ i =>
          have := (hn.pair i).mpr h
          rw [← done i (by omega)] at this
          rw [h]; exact (wf.pair i).mp this
  · rename_i hs
    simp only [not_or] at hs
    have ht : t k ≠ .tail := by
      intro h
      cases k with
      | zero => exact wf.zero h
      | succ i =>
        have := (wf.pair i).mpr h
        rw [done i (by omega)] at this
        exact hs.2 ((hn.pair i).mp this)
    refine ⟨put_wf junk t k _ wf hs.2, ?_, ?_⟩
    · intro j hj; unfold put
      have := done j
      grind
    · intro j hj he
      have hr := rest j (by omega) he
      have hpk := hp.pair (j-1); have hnk := hn.pair (j-1); have hnk' := hn.pair k
      unfold put
      grind [Cell.isLead]

/-- Soundness at the cell level: painting `next` over `prev` gives `next` in every column below
`n`, whatever the terminal leaves in destroyed halves. -/
theorem paint_sound (junk : Nat → Nat × S) (prev next : Row S) (hp : WF prev) (hn : WF next) (n : Nat) :
    ∀ j, j < n → paint junk prev next n j = next j := by
  have : Inv prev next (paint junk prev next n) n := by
    induction n with
    | zero => exact ⟨hp, by intro j h; omega, fun j _ h => h⟩
    | succ k ih => exact step_inv junk prev next _ k hp hn ih
  exact this.done
end Grid

namespace Patch
abbrev Bytes := List UInt8
/-- Splices are ordered; `skip` counts unchanged bytes since the previous splice. -/
structure Splice where
  skip : Nat
  old  : Bytes
  new  : Bytes
def apply : List Splice → Bytes → Option Bytes
  | [], s => some s
  | p :: ps, s =>
    if p.skip ≤ s.length ∧ (s.drop p.skip).take p.old.length = p.old then
      (apply ps ((s.drop p.skip).drop p.old.length)).map (s.take p.skip ++ p.new ++ ·)
    else none
def Splice.inv (p : Splice) : Splice := ⟨p.skip, p.new, p.old⟩
def inverse (ps : List Splice) : List Splice := ps.map Splice.inv

theorem undo_roundtrip (ps : List Splice) (s s' : Bytes) (h : apply ps s = some s') :
    apply (inverse ps) s' = some s := by
  induction ps generalizing s s' with
  | nil => simpa [apply, inverse, eq_comm] using h
  | cons p ps ih =>
    simp only [apply] at h
    split at h
    · rename_i hc
      obtain ⟨hl, ho⟩ := hc
      rw [Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      have := ih _ _ hr
      have ht : (s.take p.skip).length = p.skip := by simp [Nat.min_eq_left hl]
      have e : s.take p.skip ++ p.old ++ (s.drop p.skip).drop p.old.length = s := by
        conv => lhs; lhs; rhs; rw [← ho]
        rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
      have d : (s.take p.skip ++ p.new ++ r).drop p.skip = p.new ++ r := by
        rw [List.append_assoc]; conv => lhs; arg 1; rw [← ht]
        simp
      have tk : (s.take p.skip ++ p.new ++ r).take p.skip = s.take p.skip := by
        rw [List.append_assoc]; conv => lhs; arg 1; rw [← ht]
        simp
      simp only [inverse, List.map_cons, apply, Splice.inv]
      rw [d, tk]
      rw [ite_eq_left ⟨by simp [Nat.min_eq_left hl], by simp⟩]
      simp only [List.drop_left]
      show Option.map _ (apply (inverse ps) r) = _
      rw [this]; exact congrArg some e
    · cases h
end Patch

namespace Session
structure Node (α : Type) where
  parent : Option Nat
  body : α
abbrev Log (α : Type) := List (Node α)
def WF {α} (l : Log α) : Prop := ∀ (i : Nat) (n : Node α), l[i]? = some n → ∀ p, n.parent = some p → p < i
def append {α} (l : Log α) (p : Option Nat) (b : α) : Log α := l ++ [⟨p, b⟩]
/-- Ancestors, nearest first. Fuel `i + 1` suffices because parents have smaller indices. -/
def chain {α} (l : Log α) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, i => match l[i]? with
    | none => []
    | some n => i :: (match n.parent with | none => [] | some p => chain l f p)
theorem append_get {α} (l : Log α) (p b) (i : Nat) (h : i < l.length) : (append l p b)[i]? = l[i]? := by
  simp [append, List.getElem?_append_left h]
theorem append_chain {α} (l : Log α) (p b) (hw : WF l) (f i : Nat) (h : i < l.length) :
    chain (append l p b) f i = chain l f i := by
  induction f generalizing i with
  | zero => rfl
  | succ f ih =>
    simp only [chain, append_get l p b i h]
    cases hn : l[i]? with
    | none => rfl
    | some n =>
      cases hq : n.parent with
      | none => simp [hq]
      | some q => simp only [hq]; rw [ih q (Nat.lt_trans (hw i n hn q hq) h)]
theorem append_wf {α} (l : Log α) (p b) (hw : WF l) (hp : ∀ q, p = some q → q < l.length) : WF (append l p b) := by
  intro i n hn q hq
  by_cases h : i < l.length
  · rw [append_get l p b i h] at hn; exact hw i n hn q hq
  · have hi : i = l.length := by
      have := (List.getElem?_eq_some_iff.mp hn).1; simp [append] at this; omega
    subst hi; simp [append] at hn; subst hn; exact hp q hq
end Session

#print axioms Grid.paint_sound
#print axioms Patch.undo_roundtrip
#print axioms Session.append_chain
#print axioms Session.append_wf
