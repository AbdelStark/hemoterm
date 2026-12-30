namespace Hemoterm.Width

structure ScalarRange where
  start : Nat
  stop : Nat
  width : Nat
  deriving Inhabited

structure FlagRange where
  start : Nat
  stop : Nat
  deriving Inhabited

def hexDigit (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'A' ≤ c && c ≤ 'F' then 10 + c.toNat - 'A'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + c.toNat - 'a'.toNat
  else panic! "width table: bad hex digit"

def parseHex (text : String) : Nat :=
  text.foldl (fun n c => n * 16 + hexDigit c) 0

def dataLines (text : String) : List String :=
  text.splitOn "\n" |>.filter fun line => !line.isEmpty && !line.startsWith "#"

def parseScalarLine (line : String) : ScalarRange :=
  match line.splitOn "\t" with
  | [start, stop, width] =>
    { start := parseHex start, stop := parseHex stop, width := width.toNat! }
  | _ => panic! "width table: bad scalar line"

def parseFlagLine (line : String) : FlagRange :=
  match line.splitOn "\t" with
  | [start, stop] => { start := parseHex start, stop := parseHex stop }
  | _ => panic! "width table: bad flag line"

def widthRanges : Array ScalarRange :=
  (dataLines (include_str "../data/width.tsv")).map parseScalarLine |>.toArray

def pictRanges : Array FlagRange :=
  (dataLines (include_str "../data/pict.tsv")).map parseFlagLine |>.toArray

def prependRanges : Array FlagRange :=
  (dataLines (include_str "../data/prepend.tsv")).map parseFlagLine |>.toArray

def extendRanges : Array FlagRange :=
  (dataLines (include_str "../data/extend.tsv")).map parseFlagLine |>.toArray

def inFlag (ranges : Array FlagRange) (cp : Nat) : Bool :=
  if cp = 0x20 then false
  else ranges.any fun r => r.start ≤ cp && cp ≤ r.stop

def scalarWidthNat (cp : Nat) : Nat :=
  if cp = 0x20 || cp = 0xFFFD then 1
  else
    match widthRanges.find? (fun r => r.start ≤ cp && cp ≤ r.stop) with
    | some r => r.width
    | none => 1

def scalarWidth (c : Char) : Nat :=
  scalarWidthNat c.toNat

def isModifier (cp : Nat) : Bool :=
  0x1F3FB ≤ cp && cp ≤ 0x1F3FF

def clusterWidthList : List Char → Nat
  | [] => 0
  | c :: rest =>
    let rec walk (rest : List Char) (width : Nat) (pict emoji prepend : Bool) : Nat :=
      match rest with
      | [] => width
      | d :: ds =>
        let cp := d.toNat
        let width' :=
          if width = 1 &&
              (cp = 0xFE0F ||
                (inFlag pictRanges cp && emoji) ||
                (pict && isModifier cp) ||
                (prepend && scalarWidth d = 2)) then
            2
          else
            width
        let pict' := inFlag pictRanges cp || (pict && inFlag extendRanges cp)
        let emoji' := pict && cp = 0x200D
        let prepend' := inFlag prependRanges cp
        walk ds width' pict' emoji' prepend'
    walk rest (scalarWidth c) (inFlag pictRanges c.toNat) false (inFlag prependRanges c.toNat)

def clusterWidth (text : String) : Nat :=
  clusterWidthList text.toList

def rangesSorted : Bool :=
  Id.run do
    let mut prevStop : Option Nat := none
    for r in widthRanges do
      if r.start > r.stop then return false
      if r.width > 2 then return false
      match prevStop with
      | none =>
        if r.start ≠ 0 then return false
      | some stop =>
        if r.start ≠ stop + 1 then return false
      prevStop := some r.stop
    prevStop == some 0x10FFFF

#guard rangesSorted
#guard scalarWidth 'a' == 1
#guard scalarWidth ' ' == 1
#guard scalarWidth (Char.ofNat 0xFFFD) == 1
#guard scalarWidth '中' == 2
#guard scalarWidth '́' == 0
#guard scalarWidth (Char.ofNat 0x00AD) == 1
#guard scalarWidth (Char.ofNat 0x115F) == 2
#guard scalarWidth (Char.ofNat 0x1161) == 0
#guard scalarWidth (Char.ofNat 0x11A8) == 0
#guard scalarWidth (Char.ofNat 0x2065) == 0
#guard clusterWidth "a" == 1
#guard clusterWidth "中" == 2
#guard clusterWidth "é" == 1
#guard clusterWidth "́" == 0
#guard clusterWidth "👨‍👩‍👧‍👦" == 2
#guard clusterWidth "❤️‍🔥" == 2
#guard clusterWidth "❤‍☠" == 2
#guard clusterWidth "❤‍" == 1
#guard clusterWidth "🇺🇸" == 2
#guard clusterWidth "🇺" == 2
#guard clusterWidth "#️⃣" == 2
#guard clusterWidth "1️⃣" == 2
#guard clusterWidth "☝🏻" == 2
#guard clusterWidth "⛹🏼" == 2
#guard clusterWidth "✌🏽" == 2
#guard clusterWidth "✍🏾" == 2
#guard clusterWidth "🖐🏿" == 2
#guard clusterWidth "a🏻" == 1
#guard clusterWidth "❤︎" == 1
#guard clusterWidth "❤️" == 2
#guard clusterWidth "각" == 2
#guard clusterWidth "한" == 2
#guard clusterWidth "؀漢" == 2
#guard clusterWidth "؀؀漢" == 2
#guard clusterWidth "؀😀" == 2
#guard clusterWidth "؀❤️‍🔥" == 2
#guard clusterWidth "؀☝🏻" == 2
#guard clusterWidth "؀a" == 1
#guard clusterWidth "😀" == 2
#guard clusterWidth "👍" == 2
#guard clusterWidth "👍🏽" == 2
#guard clusterWidth "👩‍💻" == 2
#guard clusterWidth "🏳️‍🌈" == 2
#guard clusterWidth "👁️‍🗨️" == 2
#guard clusterWidth (String.singleton (Char.ofNat 0x00AD)) == 1
#guard clusterWidth (String.singleton (Char.ofNat 0x200B)) == 0
#guard clusterWidth "\t" == 0
#guard clusterWidth "#️" == 2
#guard clusterWidth "©" == 1
#guard clusterWidth "©️" == 2
#guard clusterWidth "👨🏻‍👩🏼" == 2
#guard clusterWidth "🇯🇵" == 2
#guard clusterWidth "👩‍❤️‍💋‍👨" == 2
#guard clusterWidth "ȩ́" == 1
#guard clusterWidth "Ａ" == 2
#guard clusterWidth "α" == 1

end Hemoterm.Width
