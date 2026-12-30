import Hemoterm.Grid
import Hemoterm.Style

namespace Hemoterm

open Hemoterm.Grid
open Hemoterm.Style

inductive Op where
  | write (c : Char)
  | sgrReset
  | sgr (params : List Nat)
  | cup (row col : Nat)
  | cuf (n : Nat)
  | eraseLine
  | clear
  | hideCursor
  | showCursor
  | beginSync
  | endSync
  | setScrollRegion (top bottom : Nat)
  | scrollUp (n : Nat)
  | resetScrollRegion
  deriving DecidableEq, Repr, BEq

def esc : Char := Char.ofNat 0x1B

def csi : List Char := [esc, '[']

def isDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def digitVal (c : Char) : Nat :=
  c.toNat - '0'.toNat

def digitChar (d : Nat) : Char :=
  Char.ofNat ('0'.toNat + d)

def encodeNat (n : Nat) : List Char :=
  if n < 10 then [digitChar n]
  else encodeNat (n / 10) ++ [digitChar (n % 10)]
termination_by n
decreasing_by
  have hn : 10 ≤ n := Nat.le_of_not_gt ‹¬ n < 10›
  exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide : 0 < 10) hn) (by decide)

def encodeParams : List Nat → List Char
  | [] => []
  | [n] => encodeNat n
  | n :: rest => encodeNat n ++ ';' :: encodeParams rest

def Op.encode : Op → List Char
  | .write c => [c]
  | .sgrReset => csi ++ ['m']
  | .sgr params => csi ++ encodeParams params ++ ['m']
  | .cup row col =>
    if row = 0 && col = 0 then csi ++ ['H']
    else if col = 0 then csi ++ encodeNat (row + 1) ++ ['H']
    else csi ++ encodeNat (row + 1) ++ ';' :: encodeNat (col + 1) ++ ['H']
  | .cuf n =>
    if n = 1 then csi ++ ['C'] else csi ++ encodeNat n ++ ['C']
  | .eraseLine => csi ++ ['K']
  | .clear => csi ++ encodeNat 2 ++ ['J']
  | .hideCursor => csi ++ ['?', '2', '5', 'l']
  | .showCursor => csi ++ ['?', '2', '5', 'h']
  | .beginSync => csi ++ ['?', '2', '0', '2', '6', 'h']
  | .endSync => csi ++ ['?', '2', '0', '2', '6', 'l']
  | .setScrollRegion top bottom =>
    csi ++ encodeNat (top + 1) ++ ';' :: encodeNat bottom ++ ['r']
  | .scrollUp n => csi ++ encodeNat n ++ ['S']
  | .resetScrollRegion => csi ++ ['r']

def parseNatMore (n : Nat) : List Char → Option (Nat × List Char)
  | [] => some (n, [])
  | c :: rest =>
    if isDigit c then parseNatMore (n * 10 + digitVal c) rest
    else some (n, c :: rest)

def parseNat : List Char → Option (Nat × List Char)
  | [] => none
  | c :: rest =>
    if !isDigit c then none
    else if c = '0' then
      match rest with
      | d :: _ => if isDigit d then none else some (0, rest)
      | [] => some (0, [])
    else parseNatMore (digitVal c) rest

def parseParamList : Nat → List Nat → List Char → Option (List Nat × List Char)
  | 0, _, _ => none
  | fuel + 1, acc, input =>
    match parseNat input with
    | none => none
    | some (n, rest) =>
      match rest with
      | ';' :: rest' => parseParamList fuel (acc ++ [n]) rest'
      | _ => some (acc ++ [n], rest)

def parseParams : List Char → Option (List Nat × List Char)
  | [] => none
  | c :: rest =>
    if isDigit c then parseParamList (c :: rest).length [] (c :: rest)
    else some ([], c :: rest)

def parsePrivate : List Char → Option (Op × List Char)
  | '2' :: '5' :: 'h' :: rest => some (.showCursor, rest)
  | '2' :: '5' :: 'l' :: rest => some (.hideCursor, rest)
  | '2' :: '0' :: '2' :: '6' :: 'h' :: rest => some (.beginSync, rest)
  | '2' :: '0' :: '2' :: '6' :: 'l' :: rest => some (.endSync, rest)
  | _ => none

def parseCsiBody : List Char → Option (Op × List Char)
  | [] => none
  | '?' :: rest => parsePrivate rest
  | input =>
    match parseParams input with
    | none => none
    | some (params, rest) =>
      match rest with
      | [] => none
      | final :: rest' =>
        match params, final with
        | [], 'H' => some (.cup 0 0, rest')
        | [], 'C' => some (.cuf 1, rest')
        | [], 'K' => some (.eraseLine, rest')
        | [], 'm' => some (.sgrReset, rest')
        | [], 'r' => some (.resetScrollRegion, rest')
        | [n], 'H' => if n = 0 then none else some (.cup (n - 1) 0, rest')
        | [n], 'C' => if n = 0 then none else some (.cuf n, rest')
        | [n], 'S' => if n = 0 then none else some (.scrollUp n, rest')
        | [2], 'J' => some (.clear, rest')
        | [n], 'm' => some (.sgr [n], rest')
        | [row, col], 'H' =>
          if row = 0 || col = 0 then none else some (.cup (row - 1) (col - 1), rest')
        | [top, bottom], 'r' =>
          if top = 0 || bottom = 0 then none else some (.setScrollRegion (top - 1) bottom, rest')
        | _ :: _ :: _, 'm' => some (.sgr params, rest')
        | _, _ => none

def parseCsi : List Char → Option (Op × List Char)
  | '[' :: rest => parseCsiBody rest
  | _ => none

def takeOp : List Char → Option (Op × List Char)
  | [] => none
  | c :: rest =>
    if c = esc then parseCsi rest
    else some (.write c, rest)

def decodeAux : Nat → List Char → Option (List Op)
  | 0, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    match input with
    | [] => some []
    | _ =>
      match takeOp input with
      | none => none
      | some (op, rest) =>
        match decodeAux fuel rest with
        | none => none
        | some ops => some (op :: ops)

def decode (input : List Char) : Option (List Op) :=
  decodeAux input.length input

def Op.producible : Op → Bool
  | .write c => !unsafeScalar c
  | .sgr params => !params.isEmpty
  | .cuf n => n ≥ 1
  | .scrollUp n => n ≥ 1
  | .setScrollRegion top bottom => top < bottom
  | _ => true

def producible (ops : List Op) : Bool :=
  ops.all Op.producible

def chars (text : String) : List Char :=
  text.toList

def roundtrip (ops : List Op) : Bool :=
  decode (ops.flatMap Op.encode) = some ops

#guard encodeNat 0 = ['0']
#guard encodeNat 1 = ['1']
#guard encodeNat 10 = ['1', '0']
#guard encodeNat 2026 = ['2', '0', '2', '6']
#guard parseNat ['1', '0', 'H'] = some (10, ['H'])
#guard parseNat ['0', 'H'] = some (0, ['H'])
#guard parseNat ['0', '1'] = none
#guard Op.encode (.write 'a') = ['a']
#guard Op.encode .sgrReset = chars "\u001b[m"
#guard Op.encode (.sgr [1]) = chars "\u001b[1m"
#guard Op.encode (.sgr [38, 5, 16]) = chars "\u001b[38;5;16m"
#guard Op.encode (.sgr [38, 2, 1, 2, 3]) = chars "\u001b[38;2;1;2;3m"
#guard Op.encode (.sgr [48, 5, 255]) = chars "\u001b[48;5;255m"
#guard Op.encode (.sgr [48, 2, 4, 5, 6]) = chars "\u001b[48;2;4;5;6m"
#guard Op.encode (.cup 0 0) = chars "\u001b[H"
#guard Op.encode (.cup 2 0) = chars "\u001b[3H"
#guard Op.encode (.cup 2 4) = chars "\u001b[3;5H"
#guard Op.encode (.cuf 1) = chars "\u001b[C"
#guard Op.encode (.cuf 4) = chars "\u001b[4C"
#guard Op.encode .eraseLine = chars "\u001b[K"
#guard Op.encode .clear = chars "\u001b[2J"
#guard Op.encode .hideCursor = chars "\u001b[?25l"
#guard Op.encode .showCursor = chars "\u001b[?25h"
#guard Op.encode .beginSync = chars "\u001b[?2026h"
#guard Op.encode .endSync = chars "\u001b[?2026l"
#guard Op.encode (.setScrollRegion 0 5) = chars "\u001b[1;5r"
#guard Op.encode (.scrollUp 2) = chars "\u001b[2S"
#guard Op.encode .resetScrollRegion = chars "\u001b[r"
#guard decode [] = some []
#guard decode (chars "ab") = some [.write 'a', .write 'b']
#guard decode (Op.encode (.sgr (sgrParams defaultStyle (styled .default .default boldBit)))) =
  some [.sgr [1]]
#guard decode (Op.encode (.sgr (sgrParams defaultStyle (styled (.indexed 1) .default 0)))) =
  some [.sgr [31]]
#guard decode (Op.encode (.sgr (sgrParams defaultStyle (styled (.indexed 8) .default 0)))) =
  some [.sgr [90]]
#guard decode (Op.encode (.sgr (sgrParams defaultStyle (styled (.indexed 16) .default 0)))) =
  some [.sgr [38, 5, 16]]
#guard decode (Op.encode (.sgr (sgrParams defaultStyle (styled (.indexed 255) .default 0)))) =
  some [.sgr [38, 5, 255]]
#guard decode (Op.encode (.sgr (sgrParams defaultStyle (styled (.rgb 10 20 30) .default 0)))) =
  some [.sgr [38, 2, 10, 20, 30]]
#guard decode (Op.encode (.sgr (sgrParams defaultStyle (styled .default (.indexed 9) 0)))) =
  some [.sgr [101]]
#guard decode (Op.encode (.sgr (sgrParams defaultStyle (styled .default (.rgb 7 8 9) 0)))) =
  some [.sgr [48, 2, 7, 8, 9]]
#guard decode (Op.encode (.sgr (sgrParams defaultStyle (styled .default (.indexed 200) 0)))) =
  some [.sgr [48, 5, 200]]
#guard decode (chars "\u001b[0;1;31m") = some [.sgr [0, 1, 31]]
#guard decode (chars "\u001b[Z") = none
#guard decode (chars "\u001b[") = none
#guard decode [esc] = none
#guard decode (chars "\u001b[?1049h") = none
#guard decode (chars "\u001b[01C") = none
#guard roundtrip [.write 'x', .cuf 1, .sgrReset, .cup 0 0, .clear]
#guard roundtrip [
  .beginSync, .hideCursor, .sgrReset, .cup 0 0, .clear,
  .setScrollRegion 1 8, .scrollUp 2, .resetScrollRegion,
  .cup 3 0, .sgr [1, 31], .write 'A', .cuf 2, .eraseLine,
  .showCursor, .endSync
]
#guard producible [.write 'a', .cuf 1, .scrollUp 1, .setScrollRegion 0 2]
#guard !producible [.write esc]
#guard !producible [.cuf 0]
#guard !producible [.sgr []]


theorem digit_valid (d : Nat) (h : d < 10) : (48 + d).isValidChar := by
  unfold Nat.isValidChar
  exact Or.inl (by omega)

theorem digitChar_toNat (d : Nat) (h : d < 10) : (digitChar d).toNat = 48 + d := by
  unfold digitChar
  have h0 : '0'.toNat = 48 := by decide
  rw [h0]
  have hv := digit_valid d h
  unfold Char.ofNat
  rw [dite_eq_left hv]
  unfold Char.ofNatAux Char.toNat
  simp
  omega

theorem digitVal_digitChar (d : Nat) (h : d < 10) : digitVal (digitChar d) = d := by
  unfold digitVal
  rw [digitChar_toNat d h]
  have h0 : '0'.toNat = 48 := by decide
  omega

theorem char_le_toNat {a b : Char} : a ≤ b ↔ a.toNat ≤ b.toNat := by
  rw [Char.le_def, UInt32.le_iff_toNat_le]
  rfl

theorem isDigit_digitChar (d : Nat) (h : d < 10) : isDigit (digitChar d) = true := by
  unfold isDigit
  have ht := digitChar_toNat d h
  have h0 : decide ('0' ≤ digitChar d) = true := by
    apply decide_eq_true
    rw [char_le_toNat, ht]
    have : '0'.toNat = 48 := by decide
    omega
  have h9 : decide (digitChar d ≤ '9') = true := by
    apply decide_eq_true
    rw [char_le_toNat, ht]
    have : '9'.toNat = 57 := by decide
    omega
  simp [h0, h9]

theorem isDigit_zero : isDigit '0' = true := by
  decide

theorem digitChar_zero : digitChar 0 = '0' := by
  decide

theorem digitChar_ne_zero (d : Nat) (h0 : 0 < d) (h : d < 10) : digitChar d ≠ '0' := by
  intro eq
  have := congrArg Char.toNat eq
  rw [digitChar_toNat d h] at this
  have : '0'.toNat = 48 := by decide
  omega

theorem mod_ten_lt (n : Nat) : n % 10 < 10 :=
  Nat.mod_lt n (by decide)

theorem encodeNat_lt (n : Nat) (h : n < 10) : encodeNat n = [digitChar n] := by
  unfold encodeNat
  simp [h]

theorem encodeNat_ge (n : Nat) (h : ¬ n < 10) :
    encodeNat n = encodeNat (n / 10) ++ [digitChar (n % 10)] := by
  conv => lhs; unfold encodeNat
  simp [h]

theorem encodeNat_digits (n : Nat) : (encodeNat n).all isDigit = true := by
  induction n using encodeNat.induct with
  | case1 n h =>
    rw [encodeNat_lt n h, List.all_cons, List.all_nil, isDigit_digitChar n h]
    rfl
  | case2 n h ih =>
    have hd : n % 10 < 10 := mod_ten_lt n
    rw [encodeNat_ge n h, List.all_append, ih, List.all_cons, List.all_nil,
      isDigit_digitChar (n % 10) hd]
    rfl

theorem encodeNat_ne_nil (n : Nat) : encodeNat n ≠ [] := by
  by_cases h : n < 10
  · rw [encodeNat_lt n h]; simp
  · rw [encodeNat_ge n h]; simp

theorem encodeNat_head_nonzero (n : Nat) (h : 0 < n) :
    ∃ c rest, encodeNat n = c :: rest ∧ c ≠ '0' := by
  induction n using encodeNat.induct with
  | case1 n hn =>
    refine ⟨digitChar n, [], ?_, digitChar_ne_zero n h hn⟩
    rw [encodeNat_lt n hn]
  | case2 n hn ih =>
    have hdiv : 0 < n / 10 := Nat.div_pos (Nat.le_of_not_gt hn) (by decide)
    obtain ⟨c, rest, heq, hc⟩ := ih hdiv
    refine ⟨c, rest ++ [digitChar (n % 10)], ?_, hc⟩
    rw [encodeNat_ge n hn, heq]
    rfl

def startsDigit : List Char → Bool
  | c :: _ => isDigit c
  | [] => false

theorem parseNatMore_stop (n : Nat) (rest : List Char) (h : startsDigit rest = false) :
    parseNatMore n rest = some (n, rest) := by
  cases rest with
  | nil => simp [parseNatMore]
  | cons c rest =>
    simp [startsDigit] at h
    simp [parseNatMore, h]

theorem parseNatMore_append (n : Nat) (ds rest : List Char)
    (hds : ds.all isDigit = true) (hrest : startsDigit rest = false) :
    parseNatMore n (ds ++ rest) =
      some (ds.foldl (fun acc c => acc * 10 + digitVal c) n, rest) := by
  induction ds generalizing n with
  | nil =>
    simp [parseNatMore_stop n rest hrest]
  | cons c ds ih =>
    rw [List.all_cons] at hds
    have hc : isDigit c = true := (Bool.and_eq_true_iff.mp hds).1
    have hds' : ds.all isDigit = true := (Bool.and_eq_true_iff.mp hds).2
    simp [parseNatMore, hc, ih (n * 10 + digitVal c) hds']

theorem fold_encodeNat (n : Nat) :
    (encodeNat n).foldl (fun acc c => acc * 10 + digitVal c) 0 = n := by
  induction n using encodeNat.induct with
  | case1 n h =>
    rw [encodeNat_lt n h]
    simp [digitVal_digitChar n h]
  | case2 n h ih =>
    have hd : n % 10 < 10 := mod_ten_lt n
    rw [encodeNat_ge n h, List.foldl_append, ih]
    simp [digitVal_digitChar (n % 10) hd]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n 10

theorem parseNat_encodeNat (n : Nat) (rest : List Char) (hrest : startsDigit rest = false) :
    parseNat (encodeNat n ++ rest) = some (n, rest) := by
  by_cases hn : n < 10
  · rw [encodeNat_lt n hn]
    simp
    by_cases hz : n = 0
    · subst hz
      rw [digitChar_zero]
      cases rest with
      | nil => simp [parseNat, isDigit_zero]
      | cons c rest =>
        simp [startsDigit] at hrest
        simp [parseNat, isDigit_zero, hrest]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hz
      have hne := digitChar_ne_zero n hpos hn
      have hd := isDigit_digitChar n hn
      cases rest with
      | nil =>
        simp [parseNat, hd, hne, parseNatMore, digitVal_digitChar n hn]
      | cons c rest =>
        simp [startsDigit] at hrest
        simp [parseNat, hd, hne, parseNatMore, hrest, digitVal_digitChar n hn]
  · have hpos : 0 < n := Nat.pos_of_ne_zero (fun z => by subst z; exact hn (by decide))
    obtain ⟨c, tail, heq, hc⟩ := encodeNat_head_nonzero n hpos
    have hdigits := encodeNat_digits n
    rw [heq] at hdigits
    rw [List.all_cons] at hdigits
    have hcDigit : isDigit c = true := (Bool.and_eq_true_iff.mp hdigits).1
    have htail : tail.all isDigit = true := (Bool.and_eq_true_iff.mp hdigits).2
    rw [heq]
    change parseNat (c :: (tail ++ rest)) = some (n, rest)
    simp [parseNat, hcDigit, hc]
    have hmore := parseNatMore_append (digitVal c) tail rest htail hrest
    rw [hmore]
    have hfold := fold_encodeNat n
    rw [heq] at hfold
    simp [List.foldl] at hfold
    simp [hfold]

theorem startsDigit_false (c : Char) (rest : List Char) (h : isDigit c = false) :
    startsDigit (c :: rest) = false :=
  h

theorem isDigit_semicolon : isDigit ';' = false := by decide
theorem isDigit_H : isDigit 'H' = false := by decide
theorem isDigit_C : isDigit 'C' = false := by decide
theorem isDigit_K : isDigit 'K' = false := by decide
theorem isDigit_m : isDigit 'm' = false := by decide
theorem isDigit_r : isDigit 'r' = false := by decide
theorem isDigit_S : isDigit 'S' = false := by decide
theorem isDigit_J : isDigit 'J' = false := by decide

theorem encodeParams_ne_nil {params : List Nat} (h : params ≠ []) :
    encodeParams params ≠ [] := by
  cases params with
  | nil => cases h rfl
  | cons n rest =>
    cases rest with
    | nil =>
      simp [encodeParams]
      exact encodeNat_ne_nil n
    | cons m rest =>
      simp [encodeParams]

theorem encodeParams_cons_cons (n m : Nat) (rest : List Nat) :
    encodeParams (n :: m :: rest) = encodeNat n ++ ';' :: encodeParams (m :: rest) :=
  rfl

theorem encodeParams_singleton (n : Nat) : encodeParams [n] = encodeNat n :=
  rfl

def notSemi : List Char → Prop
  | ';' :: _ => False
  | _ => True

theorem parseParamList_encode (fuel : Nat) (acc params : List Nat) (suffix : List Char)
    (hne : params ≠ [])
    (hsuf : suffix ≠ [] ∧ startsDigit suffix = false)
    (hsep : notSemi suffix)
    (hfuel : params.length ≤ fuel) :
    parseParamList fuel acc (encodeParams params ++ suffix) = some (acc ++ params, suffix) := by
  induction params generalizing fuel acc with
  | nil => cases hne rfl
  | cons n params ih =>
    cases fuel with
    | zero =>
      simp at hfuel
    | succ fuel =>
      cases params with
      | nil =>
        have hparse := parseNat_encodeNat n suffix hsuf.2
        simp [encodeParams_singleton, parseParamList, hparse]
        cases suffix with
        | nil => cases hsuf.1 rfl
        | cons c rest =>
          have hc : c ≠ ';' := by
            intro eq
            subst eq
            exact hsep
          simp [hc]
      | cons m rest =>
        have hsd : startsDigit (';' :: (encodeParams (m :: rest) ++ suffix)) = false :=
          isDigit_semicolon
        have hparse := parseNat_encodeNat n (';' :: (encodeParams (m :: rest) ++ suffix)) hsd
        have hlen : (m :: rest).length ≤ fuel := by
          simp at hfuel
          omega
        have hne' : m :: rest ≠ [] := by simp
        simp [encodeParams_cons_cons, parseParamList, hparse]
        have hrec := ih fuel (acc ++ [n]) hne' hlen
        simpa [List.append_assoc] using hrec

theorem encodeNat_length_pos (n : Nat) : 0 < (encodeNat n).length := by
  cases h : encodeNat n with
  | nil => exact (encodeNat_ne_nil n h).elim
  | cons c rest => simp

theorem encodeParams_length (params : List Nat) :
    params.length ≤ (encodeParams params).length := by
  induction params with
  | nil => simp [encodeParams]
  | cons n rest ih =>
    cases rest with
    | nil =>
      simp [encodeParams]
      exact encodeNat_length_pos n
    | cons m rest =>
      rw [encodeParams_cons_cons]
      have hpos := encodeNat_length_pos n
      simp [List.length_append, List.length_cons]
      have htail : rest.length + 1 ≤ (encodeParams (m :: rest)).length := by
        simpa using ih
      have hsum := Nat.add_le_add hpos htail
      omega

theorem encodeParams_head_digit {params : List Nat} (h : params ≠ []) :
    ∃ c rest, encodeParams params = c :: rest ∧ isDigit c = true := by
  cases params with
  | nil => cases h rfl
  | cons n rest =>
    have hd := encodeNat_digits n
    cases hn : encodeNat n with
    | nil => exact (encodeNat_ne_nil n hn).elim
    | cons c cs =>
      rw [hn] at hd
      rw [List.all_cons] at hd
      have hc : isDigit c = true := (Bool.and_eq_true_iff.mp hd).1
      cases rest with
      | nil =>
        refine ⟨c, cs, ?_, hc⟩
        simp [encodeParams, hn]
      | cons m rest =>
        refine ⟨c, cs ++ ';' :: encodeParams (m :: rest), ?_, hc⟩
        simp [encodeParams, hn]

theorem parseParams_encode (params : List Nat) (final : Char) (rest : List Char)
    (hne : params ≠ [])
    (hfinal : isDigit final = false)
    (hsep : final ≠ ';') :
    parseParams (encodeParams params ++ final :: rest) = some (params, final :: rest) := by
  obtain ⟨c, cs, henc, hstart⟩ := encodeParams_head_digit hne
  have hlen : params.length ≤ (encodeParams params ++ final :: rest).length := by
    have hp := encodeParams_length params
    simp [List.length_append, List.length_cons]
    omega
  rw [henc]
  simp [parseParams, hstart]
  have hsuf : (final :: rest) ≠ [] ∧ startsDigit (final :: rest) = false := ⟨by simp, hfinal⟩
  have hns : notSemi (final :: rest) := by
    simp [notSemi, hsep]
  have hlist := parseParamList_encode (encodeParams params ++ final :: rest).length [] params
    (final :: rest) hne hsuf hns hlen
  rw [henc] at hlist
  simpa using hlist

theorem parseParams_final (final : Char) (rest : List Char) (hfinal : isDigit final = false) :
    parseParams (final :: rest) = some ([], final :: rest) := by
  simp [parseParams, hfinal]

theorem not_digit_letter (c : Char)
    (h : c = 'H' ∨ c = 'C' ∨ c = 'K' ∨ c = 'm' ∨ c = 'r' ∨ c = 'S' ∨ c = 'J') :
    isDigit c = false := by
  rcases h with h | h | h | h | h | h | h <;> subst h <;> decide

theorem letter_ne_semi (c : Char)
    (h : c = 'H' ∨ c = 'C' ∨ c = 'K' ∨ c = 'm' ∨ c = 'r' ∨ c = 'S' ∨ c = 'J') :
    c ≠ ';' := by
  rcases h with h | h | h | h | h | h | h <;> subst h <;> decide

theorem parseCsiBody_no_params (final : Char) (rest : List Char)
    (hf : isDigit final = false) :
    parseParams (final :: rest) = some ([], final :: rest) :=
  parseParams_final final rest hf

theorem succ_ne_zero (n : Nat) : n + 1 ≠ 0 :=
  Nat.succ_ne_zero n

theorem parseCsiBody_cup0 : parseCsiBody ('H' :: rest) = some (.cup 0 0, rest) := by
  simp [parseCsiBody, parseParams, isDigit_H]

theorem takeOp_csi (body rest : List Char) :
    takeOp (esc :: '[' :: (body ++ rest)) = parseCsiBody (body ++ rest) := by
  have h : esc = esc := rfl
  simp [takeOp, parseCsi]

theorem write_ne_esc (c : Char) (h : unsafeScalar c = false) : c ≠ esc := by
  intro eq
  subst eq
  have : unsafeScalar esc = true := by decide
  simp [this] at h

theorem takeOp_write (c : Char) (rest : List Char) (h : c ≠ esc) :
    takeOp (c :: rest) = some (.write c, rest) := by
  simp [takeOp, h]

theorem parse_one_param (n : Nat) (final : Char) (rest : List Char)
    (hf : isDigit final = false) (hs : final ≠ ';') :
    parseParams (encodeNat n ++ final :: rest) = some ([n], final :: rest) :=
  parseParams_encode [n] final rest (by simp) hf hs

theorem parse_two_params (a b : Nat) (final : Char) (rest : List Char)
    (hf : isDigit final = false) (hs : final ≠ ';') :
    parseParams (encodeNat a ++ ';' :: encodeNat b ++ final :: rest) =
      some ([a, b], final :: rest) := by
  have := parseParams_encode [a, b] final rest (by simp) hf hs
  simpa [encodeParams] using this

theorem digit_ne_question (c : Char) (h : isDigit c = true) : c ≠ '?' := by
  intro eq
  subst eq
  have : isDigit '?' = false := by decide
  simp [this] at h

theorem encodeNat_head (n : Nat) : ∃ c cs, encodeNat n = c :: cs ∧ c ≠ '?' := by
  have hd := encodeNat_digits n
  cases henc : encodeNat n with
  | nil => exact (encodeNat_ne_nil n henc).elim
  | cons c cs =>
    rw [henc, List.all_cons] at hd
    have hc : isDigit c = true := (Bool.and_eq_true_iff.mp hd).1
    exact ⟨c, cs, rfl, digit_ne_question c hc⟩

theorem encodeParams_head_ne (params : List Nat) (h : params ≠ []) :
    ∃ c cs, encodeParams params = c :: cs ∧ c ≠ '?' := by
  obtain ⟨c, cs, henc, hd⟩ := encodeParams_head_digit h
  exact ⟨c, cs, henc, digit_ne_question c hd⟩

theorem takeOp_csi_rest (input : List Char) :
    takeOp (csi ++ input) = parseCsiBody input := by
  simp [csi, takeOp, parseCsi]

theorem parseCsiBody_sgr (params : List Nat) (rest : List Char) (h : params ≠ []) :
    parseCsiBody (encodeParams params ++ 'm' :: rest) = some (.sgr params, rest) := by
  obtain ⟨c, cs, henc, hne⟩ := encodeParams_head_ne params h
  have hp := parseParams_encode params 'm' rest h isDigit_m (by decide)
  simp [henc] at hp ⊢
  simp [parseCsiBody, hne, hp]
  cases params with
  | nil => cases h rfl
  | cons n restp =>
    cases restp with
    | nil => simp
    | cons m restp => simp

theorem parseCsiBody_one_H (n : Nat) (rest : List Char) (hn : n ≠ 0) :
    parseCsiBody (encodeNat n ++ 'H' :: rest) = some (.cup (n - 1) 0, rest) := by
  obtain ⟨c, cs, henc, hne⟩ := encodeNat_head n
  have hp := parse_one_param n 'H' rest isDigit_H (by decide)
  simp [henc] at hp ⊢
  simp [parseCsiBody, hne, hp, hn]

theorem parseCsiBody_two_H (row col : Nat) (rest : List Char)
    (hr : row ≠ 0) (hc : col ≠ 0) :
    parseCsiBody (encodeNat row ++ ';' :: (encodeNat col ++ 'H' :: rest)) =
      some (.cup (row - 1) (col - 1), rest) := by
  obtain ⟨c, cs, henc, hne⟩ := encodeNat_head row
  have hp := parse_two_params row col 'H' rest isDigit_H (by decide)
  simp [List.append_assoc] at hp
  simp [henc] at hp ⊢
  simp [parseCsiBody, hne, hp, hr, hc]

theorem parseCsiBody_one_C (n : Nat) (rest : List Char) (hn : n ≠ 0) :
    parseCsiBody (encodeNat n ++ 'C' :: rest) = some (.cuf n, rest) := by
  obtain ⟨c, cs, henc, hne⟩ := encodeNat_head n
  have hp := parse_one_param n 'C' rest isDigit_C (by decide)
  simp [henc] at hp ⊢
  simp [parseCsiBody, hne, hp, hn]

theorem parseCsiBody_one_S (n : Nat) (rest : List Char) (hn : n ≠ 0) :
    parseCsiBody (encodeNat n ++ 'S' :: rest) = some (.scrollUp n, rest) := by
  obtain ⟨c, cs, henc, hne⟩ := encodeNat_head n
  have hp := parse_one_param n 'S' rest isDigit_S (by decide)
  simp [henc] at hp ⊢
  simp [parseCsiBody, hne, hp, hn]

theorem parseCsiBody_clear (rest : List Char) :
    parseCsiBody (encodeNat 2 ++ 'J' :: rest) = some (.clear, rest) := by
  have henc : encodeNat 2 = ['2'] := by unfold encodeNat; simp; decide
  have hp := parse_one_param 2 'J' rest isDigit_J (by decide)
  simp [henc] at hp ⊢
  simp [parseCsiBody, hp]

theorem parseCsiBody_region (top bottom : Nat) (rest : List Char)
    (ht : top ≠ 0) (hb : bottom ≠ 0) :
    parseCsiBody (encodeNat top ++ ';' :: (encodeNat bottom ++ 'r' :: rest)) =
      some (.setScrollRegion (top - 1) bottom, rest) := by
  obtain ⟨c, cs, henc, hne⟩ := encodeNat_head top
  have hp := parse_two_params top bottom 'r' rest isDigit_r (by decide)
  simp [List.append_assoc] at hp
  simp [henc] at hp ⊢
  simp [parseCsiBody, hne, hp, ht, hb]

theorem takeOp_encode (op : Op) (rest : List Char) (h : Op.producible op = true) :
    takeOp (Op.encode op ++ rest) = some (op, rest) := by
  cases op with
  | write c =>
    have hc : unsafeScalar c = false := by
      simpa [Op.producible] using h
    have hne := write_ne_esc c hc
    simp [Op.encode, takeOp, hne]
  | sgrReset =>
    simp [Op.encode, csi, takeOp, parseCsi, parseCsiBody, parseParams, isDigit_m]
  | sgr params =>
    have hp : params ≠ [] := by
      simp [Op.producible] at h
      exact h
    simp [Op.encode]
    rw [takeOp_csi_rest, parseCsiBody_sgr params rest hp]
  | cup row col =>
    by_cases h0 : row = 0 ∧ col = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp [Op.encode, csi, takeOp, parseCsi, parseCsiBody, parseParams, isDigit_H]
    · by_cases hc : col = 0
      · have hr : row ≠ 0 := fun hr => h0 ⟨hr, hc⟩
        have hn : row + 1 ≠ 0 := succ_ne_zero row
        simp [Op.encode, hc, hr]
        rw [takeOp_csi_rest, parseCsiBody_one_H (row + 1) rest hn,
          Nat.add_sub_cancel]
      · simp [Op.encode, hc]
        rw [takeOp_csi_rest,
          parseCsiBody_two_H (row + 1) (col + 1) rest (succ_ne_zero row) (succ_ne_zero col)]
        simp
  | cuf n =>
    have hn : n ≥ 1 := by simpa [Op.producible] using h
    by_cases h1 : n = 1
    · subst h1
      simp [Op.encode, csi, takeOp, parseCsi, parseCsiBody, parseParams, isDigit_C]
    · have hnz : n ≠ 0 := Nat.ne_of_gt hn
      simp [Op.encode, h1]
      rw [takeOp_csi_rest, parseCsiBody_one_C n rest hnz]
  | eraseLine =>
    simp [Op.encode, csi, takeOp, parseCsi, parseCsiBody, parseParams, isDigit_K]
  | clear =>
    simp [Op.encode]
    rw [takeOp_csi_rest, parseCsiBody_clear]
  | hideCursor =>
    simp [Op.encode, csi, takeOp, parseCsi, parseCsiBody, parsePrivate]
  | showCursor =>
    simp [Op.encode, csi, takeOp, parseCsi, parseCsiBody, parsePrivate]
  | beginSync =>
    simp [Op.encode, csi, takeOp, parseCsi, parseCsiBody, parsePrivate]
  | endSync =>
    simp [Op.encode, csi, takeOp, parseCsi, parseCsiBody, parsePrivate]
  | setScrollRegion top bottom =>
    have htb : top < bottom := by simpa [Op.producible] using h
    have hb : bottom ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le top) htb)
    simp [Op.encode]
    rw [takeOp_csi_rest,
      parseCsiBody_region (top + 1) bottom rest (succ_ne_zero top) hb]
    simp
  | scrollUp n =>
    have hn : n ≥ 1 := by simpa [Op.producible] using h
    have hnz : n ≠ 0 := Nat.ne_of_gt hn
    simp [Op.encode]
    rw [takeOp_csi_rest, parseCsiBody_one_S n rest hnz]
  | resetScrollRegion =>
    simp [Op.encode, csi, takeOp, parseCsi, parseCsiBody, parseParams, isDigit_r]

theorem encode_ne_nil (op : Op) : Op.encode op ≠ [] := by
  cases op with
  | cup row col =>
    simp [Op.encode, csi]
    split
    · simp
    · split <;> simp
  | cuf n =>
    simp [Op.encode, csi]
    split <;> simp
  | write c => simp [Op.encode]
  | sgrReset => simp [Op.encode, csi]
  | sgr params => simp [Op.encode, csi]
  | eraseLine => simp [Op.encode, csi]
  | clear => simp [Op.encode, csi]
  | hideCursor => simp [Op.encode, csi]
  | showCursor => simp [Op.encode, csi]
  | beginSync => simp [Op.encode, csi]
  | endSync => simp [Op.encode, csi]
  | setScrollRegion top bottom => simp [Op.encode, csi]
  | scrollUp n => simp [Op.encode, csi]
  | resetScrollRegion => simp [Op.encode, csi]

theorem decodeAux_nil : ∀ fuel, decodeAux fuel [] = some []
  | 0 => rfl
  | _ + 1 => rfl

theorem decodeAux_encode (ops : List Op) (fuel : Nat)
    (hp : producible ops = true)
    (hf : (ops.flatMap Op.encode).length ≤ fuel) :
    decodeAux fuel (ops.flatMap Op.encode) = some ops := by
  induction ops generalizing fuel with
  | nil =>
    simp [decodeAux_nil]
  | cons op ops ih =>
    have hop : Op.producible op = true := by
      simp [producible, List.all_cons] at hp
      exact hp.1
    have hops : producible ops = true := by
      simp [producible, List.all_eq_true] at hp ⊢
      exact hp.2
    have hne := encode_ne_nil op
    cases fuel with
    | zero =>
      have : (Op.encode op ++ ops.flatMap Op.encode).length = 0 := Nat.eq_zero_of_le_zero hf
      simp [List.length_append] at this
      cases henc : Op.encode op with
      | nil => exact (hne henc).elim
      | cons c cs => simp [henc] at this
    | succ fuel =>
      have htake := takeOp_encode op (ops.flatMap Op.encode) hop
      have hlen : (ops.flatMap Op.encode).length ≤ fuel := by
        simp [List.flatMap_cons, List.length_append] at hf
        have hpos : 0 < (Op.encode op).length := by
          cases henc : Op.encode op with
          | nil => exact (hne henc).elim
          | cons c cs => simp
        have hflat : (List.flatMap Op.encode ops).length =
            (List.map (fun o => (Op.encode o).length) ops).sum := by
          simp [List.length_flatMap]
        omega
      cases henc : Op.encode op with
      | nil => exact (hne henc).elim
      | cons c cs =>
        rw [henc] at htake
        simp [List.cons_append] at htake
        simp [List.flatMap_cons, henc, decodeAux, htake, ih fuel hops hlen]

theorem decode_encode (ops : List Op) (h : producible ops = true) :
    decode (ops.flatMap Op.encode) = some ops :=
  decodeAux_encode ops (ops.flatMap Op.encode).length h (Nat.le_refl _)

end Hemoterm
