import Hemoterm.Session

namespace Hemoterm

theorem append_get (l : Log) (r : Record) (i : Nat) (h : i < l.length) :
    (l.append r)[i]? = l[i]? := by
  change (l.records ++ [{ r with parent := l.head }])[i]? = l.records[i]?
  exact List.getElem?_append_left h

theorem append_get_new (l : Log) (r : Record) :
    (l.append r)[l.length]? = some { r with parent := l.head } := by
  change (l.records ++ [{ r with parent := l.head }])[l.records.length]? =
    some { r with parent := l.head }
  simp

theorem append_chain (l : Log) (r : Record) (hw : l.WF) (fuel i : Nat)
    (h : i < l.length) :
    chain (l.append r) fuel i = chain l fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    simp only [chain, append_get l r i h]
    cases hn : l[i]? with
    | none => rfl
    | some record =>
      cases hp : record.parent with
      | none => simp [hp]
      | some parent =>
        simp only [hp]
        have hlt : parent < i := hw i record hn parent hp
        rw [ih parent (Nat.lt_trans hlt h)]

theorem append_path (l : Log) (r : Record) (hw : l.WF) (i : Nat)
    (h : i < l.length) :
    (l.append r).path i = l.path i :=
  append_chain l r hw (i + 1) i h

theorem fork_path (l : Log) (to : Nat) (hw : l.WF) (i : Nat)
    (h : i < l.length) :
    (l.fork to).path i = l.path i :=
  append_path l { parent := none, body := .fork to } hw i h

theorem updateHead_lt (log : Log) (id : Nat) (head : Option Nat) (record : Record)
    (hid : id < log.length)
    (hhead : ∀ p, head = some p → p < log.length)
    (parent : Nat)
    (h : updateHead log id head record = some parent) :
    parent < log.length := by
  unfold updateHead at h
  split at h
  · split at h
    · cases h
      rename_i hto
      simp [Bool.and_eq_true, decide_eq_true_eq] at hto
      exact Nat.lt_trans hto.1 hid
    · exact hhead parent h
  · split at h
    · cases h
      rename_i hto
      simp [Bool.and_eq_true, decide_eq_true_eq] at hto
      exact Nat.lt_trans hto.1 hid
    · exact hhead parent h
  · split at h
    · cases h
      exact hid
    · exact hhead parent h

theorem scanRecords_lt (log : Log) (records : List Record) (id : Nat)
    (head : Option Nat) (parent : Nat)
    (hlen : id + records.length = log.length)
    (hhead : ∀ p, head = some p → p < log.length)
    (hscan : scanRecords log records id head = some parent) :
    parent < log.length := by
  induction records generalizing id head with
  | nil =>
    simp [scanRecords] at hscan
    exact hhead parent hscan
  | cons record rest ih =>
    simp [scanRecords] at hscan
    have hid : id < log.length := by
      simp [List.length_cons] at hlen
      omega
    refine ih (id + 1) (updateHead log id head record) ?_ ?_ hscan
    · simp [List.length_cons] at hlen
      omega
    · intro p hp
      exact updateHead_lt log id head record hid hhead p hp

theorem head_lt (log : Log) (parent : Nat) (h : log.head = some parent) :
    parent < log.length := by
  unfold Log.head at h
  refine scanRecords_lt log log.records 0 none parent ?_ ?_ h
  · simp [Log.length]
  · intro p hp
    cases hp

theorem append_wf (l : Log) (r : Record) (hw : l.WF) : (l.append r).WF := by
  intro i record hget parent hparent
  by_cases h : i < l.length
  · rw [append_get l r i h] at hget
    exact hw i record hget parent hparent
  · have hi : i = l.length := by
      have hlen : i < (l.append r).records.length :=
        (List.getElem?_eq_some_iff.mp
          (show (l.append r).records[i]? = some record from hget)).1
      have hnot : ¬ i < l.records.length := h
      simp [Log.append, Log.length] at hlen hnot ⊢
      omega
    subst hi
    have hnew := append_get_new l r
    rw [hnew] at hget
    cases hget
    cases hh : l.head with
    | none =>
      simp [hh] at hparent
    | some p =>
      simp [hh] at hparent
      subst hparent
      exact head_lt l p hh

end Hemoterm
