import Hemoterm.Width

namespace Hemoterm.Grapheme

open Hemoterm.Width

structure ClassRange where
  start : Nat
  stop : Nat
  cls : Nat
  deriving Inhabited

def parseClassLine (line : String) : ClassRange :=
  match line.splitOn "\t" with
  | [start, stop, cls] =>
    { start := parseHex start, stop := parseHex stop, cls := cls.toNat! }
  | _ => panic! "grapheme table: bad class line"

def gcbRanges : Array ClassRange :=
  (dataLines (include_str "../data/gcb.tsv")).map parseClassLine |>.toArray

def incbRanges : Array ClassRange :=
  (dataLines (include_str "../data/incb.tsv")).map parseClassLine |>.toArray

def classOf (ranges : Array ClassRange) (cp : Nat) : Nat :=
  match ranges.find? (fun r => r.start ≤ cp && cp ≤ r.stop) with
  | some r => r.cls
  | none => 0

def gcb (c : Char) : Nat :=
  if c.toNat = 0x20 then 0
  else classOf gcbRanges c.toNat

def incb (c : Char) : Nat :=
  if c.toNat = 0x20 then 0
  else classOf incbRanges c.toNat

def isControlClass (cls : Nat) : Bool :=
  cls = 1 || cls = 2 || cls = 3

def trailingRi : List Char → Nat
  | [] => 0
  | c :: rest =>
    if gcb c = 6 then trailingRi rest + 1 else 0

def dropExtendRev : List Char → List Char
  | [] => []
  | c :: rest =>
    if gcb c = 4 then dropExtendRev rest else c :: rest

def gb11 (pending : List Char) (next : Char) : Bool :=
  if !inFlag pictRanges next.toNat then false
  else
    match pending.reverse with
    | zwj :: rest =>
      zwj.toNat = 0x200D &&
        match dropExtendRev rest with
        | pict :: _ => inFlag pictRanges pict.toNat
        | [] => false
    | [] => false

def gb9c (pending : List Char) (next : Char) : Bool :=
  if incb next ≠ 1 then false
  else
    let rec walk (seenLinker : Bool) : List Char → Bool
      | [] => false
      | c :: rest =>
        if incb c = 3 then walk true rest
        else if incb c = 2 then walk seenLinker rest
        else if incb c = 1 then seenLinker
        else false
    walk false pending.reverse

def noBreak (pending : List Char) (next : Char) : Bool :=
  match pending.getLast? with
  | none => false
  | some prev =>
    let a := gcb prev
    let b := gcb next
    if a = 1 && b = 2 then true
    else if isControlClass a || isControlClass b then false
    else if a = 9 && (b = 9 || b = 10 || b = 12 || b = 13) then true
    else if (a = 12 || a = 10) && (b = 10 || b = 11) then true
    else if (a = 13 || a = 11) && b = 11 then true
    else if b = 4 || b = 5 then true
    else if b = 8 then true
    else if a = 7 then true
    else if gb9c pending next then true
    else if gb11 pending next then true
    else if a = 6 && b = 6 && trailingRi pending.reverse % 2 = 1 then true
    else false

def continuesCluster (pending : List Char) (next : Char) : Bool :=
  !pending.isEmpty && noBreak pending next

def firstCluster : List Char → List Char
  | [] => []
  | c :: rest =>
    let rec walk (cluster : List Char) : List Char → List Char
      | [] => cluster
      | d :: ds =>
        if noBreak cluster d then walk (cluster ++ [d]) ds
        else cluster
    walk [c] rest

def singleCluster (chars : List Char) : Bool :=
  !chars.isEmpty && firstCluster chars == chars

def writesContinue (chars : List Char) : Bool :=
  match chars with
  | [] => false
  | c :: rest => writesContinueWalk [c] rest
where
  writesContinueWalk (pending : List Char) : List Char → Bool
    | [] => true
    | d :: ds => continuesCluster pending d && writesContinueWalk (pending ++ [d]) ds

theorem firstCluster_singleton (c : Char) : firstCluster [c] = [c] :=
  rfl

theorem singleCluster_singleton (c : Char) : singleCluster [c] = true := by
  simp [singleCluster, firstCluster_singleton]

theorem writesContinue_singleton (c : Char) : writesContinue [c] = true :=
  rfl

theorem continues_eq_noBreak (pending : List Char) (next : Char) (h : pending ≠ []) :
    continuesCluster pending next = noBreak pending next := by
  cases pending with
  | nil => cases h rfl
  | cons c rest => simp [continuesCluster]

theorem writesContinue_of_walk (pending rest : List Char)
    (h : firstCluster.walk pending rest = pending ++ rest)
    (hne : pending ≠ []) :
    writesContinue.writesContinueWalk pending rest = true := by
  induction rest generalizing pending with
  | nil => simp [writesContinue.writesContinueWalk]
  | cons d ds ih =>
    have hnb : noBreak pending d = true := by
      unfold firstCluster.walk at h
      split at h
      · assumption
      · rename_i hfalse
        have : pending = pending ++ d :: ds := h
        simp at this
    have hwalk : firstCluster.walk (pending ++ [d]) ds = (pending ++ [d]) ++ ds := by
      unfold firstCluster.walk at h
      simp [hnb] at h
      simpa [List.append_assoc] using h
    have hne' : pending ++ [d] ≠ [] := by simp
    simp [writesContinue.writesContinueWalk, continues_eq_noBreak pending d hne, hnb]
    exact ih (pending ++ [d]) hwalk hne'

theorem writesContinue_of_singleCluster (chars : List Char)
    (h : singleCluster chars = true) :
    writesContinue chars = true := by
  unfold singleCluster at h
  simp [Bool.and_eq_true, beq_iff_eq] at h
  cases chars with
  | nil => simp at h
  | cons c rest =>
    have hfirst : firstCluster (c :: rest) = c :: rest := h.2
    have hwalk : firstCluster.walk [c] rest = [c] ++ rest := by
      simpa [firstCluster] using hfirst
    simp [writesContinue]
    exact writesContinue_of_walk [c] rest hwalk (by simp)

#guard firstCluster "é".toList == "é".toList
#guard firstCluster "ab".toList == ['a']
#guard singleCluster "é".toList
#guard singleCluster ['a']
#guard !singleCluster "ab".toList
#guard !singleCluster []
#guard writesContinue "é".toList
#guard writesContinue ['a']
#guard writesContinue "❤️".toList
#guard writesContinue "🇺🇸".toList
#guard !writesContinue "ab".toList
#guard firstCluster "\r\n".toList == "\r\n".toList
#guard firstCluster "🇺🇸x".toList == "🇺🇸".toList
#guard firstCluster "🇺🇸🇺".toList == "🇺🇸".toList
#guard firstCluster "❤️".toList == "❤️".toList
#guard firstCluster "👨‍👩‍👧‍👦".toList == "👨‍👩‍👧‍👦".toList
#guard continuesCluster "🇺".toList (Char.ofNat 0x1F1F8)
#guard !continuesCluster "🇺🇸".toList (Char.ofNat 0x1F1FA)
