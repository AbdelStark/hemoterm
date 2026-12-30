import Hemoterm.Patch

namespace Hemoterm

theorem applySplices_inverse (splices : List Splice) (source next : Bytes)
    (h : applySplices splices source = some next) :
    applySplices (splices.map Splice.inverse) next = some source := by
  induction splices generalizing source next with
  | nil =>
    simp [applySplices] at h
    simp [applySplices, h]
  | cons splice rest ih =>
    simp only [applySplices] at h
    split at h
    · rename_i hc
      obtain ⟨hskip, hold⟩ := hc
      rw [Option.map_eq_some_iff] at h
      obtain ⟨mid, hmid, rfl⟩ := h
      have hrest := ih _ _ hmid
      have htake : (source.take splice.skip).length = splice.skip := by
        simp [Nat.min_eq_left hskip]
      have hrebuild :
          source.take splice.skip ++ splice.old ++
            (source.drop splice.skip).drop splice.old.length = source := by
        conv => lhs; lhs; rhs; rw [← hold]
        rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
      have hdrop :
          (source.take splice.skip ++ splice.new ++ mid).drop splice.skip =
            splice.new ++ mid := by
        rw [List.append_assoc]
        conv => lhs; arg 1; rw [← htake]
        simp
      have htake' :
          (source.take splice.skip ++ splice.new ++ mid).take splice.skip =
            source.take splice.skip := by
        rw [List.append_assoc]
        conv => lhs; arg 1; rw [← htake]
        simp
      simp only [List.map_cons, applySplices, Splice.inverse]
      rw [hdrop, htake']
      rw [ite_eq_left ⟨by simp [Nat.min_eq_left hskip], by simp⟩]
      simp only [List.drop_left]
      show Option.map _ (applySplices (rest.map Splice.inverse) mid) = _
      rw [hrest]
      exact congrArg some hrebuild
    · cases h

theorem applyChange_inverse (change : Change) (state next : FileState)
    (h : applyChange change state = some next) :
    applyChange change.inverse next = some state := by
  cases change with
  | create bytes =>
    cases state with
    | absent =>
      simp [applyChange] at h
      subst h
      simp [Change.inverse, applyChange]
    | present current =>
      simp [applyChange] at h
  | remove bytes =>
    cases state with
    | absent =>
      simp [applyChange] at h
    | present current =>
      simp [applyChange] at h
      obtain ⟨heq, hnext⟩ := h
      subst heq
      subst hnext
      simp [Change.inverse, applyChange]
  | edit splices =>
    cases state with
    | absent =>
      simp [applyChange] at h
    | present current =>
      simp [applyChange] at h
      cases hs : applySplices splices current with
      | none =>
        simp [hs] at h
      | some mid =>
        simp [hs] at h
        subst h
        have := applySplices_inverse splices current mid hs
        simp [Change.inverse, applyChange, this]

theorem undo_roundtrip (p : Patch) (s s' : FileState) (h : p.apply s = some s') :
    p.inverse.apply s' = some s := by
  unfold Patch.apply at h
  split at h
  · rename_i hpre
    cases hc : applyChange p.change s with
    | none =>
      simp [hc] at h
    | some next =>
      simp [hc] at h
      obtain ⟨hpost, hs'⟩ := h
      subst hs'
      have hinv := applyChange_inverse p.change s next hc
      unfold Patch.apply Patch.inverse
      rw [← hpost, hinv, hpre]
      simp
  · cases h

end Hemoterm
