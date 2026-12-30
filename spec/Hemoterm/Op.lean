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

end Hemoterm
