namespace Hemoterm.Style

inductive Color where
  | default
  | indexed (n : Nat)
  | rgb (r g b : Nat)
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

structure Style where
  fg : Color
  bg : Color
  attrs : Nat
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

def defaultStyle : Style :=
  { fg := .default, bg := .default, attrs := 0 }

def boldBit : Nat := 1
def dimBit : Nat := 2
def italicBit : Nat := 4
def underlineBit : Nat := 8
def reverseBit : Nat := 16
def strikeBit : Nat := 32
def attrMask : Nat := 63

def colorOk : Color → Bool
  | .default => true
  | .indexed n => n < 256
  | .rgb r g b => r < 256 && g < 256 && b < 256

def styleOk (style : Style) : Bool :=
  colorOk style.fg && colorOk style.bg && style.attrs ≤ attrMask

def attrTable : List (Nat × Nat) :=
  [(boldBit, 1), (dimBit, 2), (italicBit, 3), (underlineBit, 4), (reverseBit, 7), (strikeBit, 9)]

def lostAttr (src dst : Nat) : Bool :=
  src &&& dst != src

def addedAttrs (src dst : Nat) : List Nat :=
  attrTable.filterMap fun pair =>
    let bit := pair.1
    let code := pair.2
    if dst &&& bit != 0 && src &&& bit == 0 then some code else none

def indexedParams (base n : Nat) : List Nat :=
  if n < 8 then [base + n]
  else if n < 16 then [base + 60 + (n - 8)]
  else [base + 8, 5, n]

def colorParams (base : Nat) : Color → List Nat
  | .default => [base + 9]
  | .indexed n => indexedParams base n
  | .rgb r g b => [base + 8, 2, r, g, b]

def fgParams (color : Color) : List Nat :=
  colorParams 30 color

def bgParams (color : Color) : List Nat :=
  colorParams 40 color

def sgrParams (src dst : Style) : List Nat :=
  if src == dst || dst == defaultStyle then []
  else
    let reset := lostAttr src.attrs dst.attrs
    let origin := if reset then defaultStyle else src
    let head := if reset then [0] else []
    let attrs := addedAttrs origin.attrs dst.attrs
    let fg := if dst.fg != origin.fg then fgParams dst.fg else []
    let bg := if dst.bg != origin.bg then bgParams dst.bg else []
    head ++ attrs ++ fg ++ bg

def styled (fg bg : Color) (attrs : Nat) : Style :=
  { fg := fg, bg := bg, attrs := attrs }

#guard sgrParams defaultStyle defaultStyle = []
#guard sgrParams defaultStyle (styled .default .default boldBit) = [1]
#guard sgrParams defaultStyle (styled .default .default (boldBit + dimBit)) = [1, 2]
#guard sgrParams (styled .default .default boldBit) defaultStyle = []
#guard sgrParams (styled .default .default boldBit) (styled .default .default dimBit) = [0, 2]
#guard sgrParams defaultStyle (styled (.indexed 1) .default 0) = [31]
#guard sgrParams defaultStyle (styled (.indexed 7) .default 0) = [37]
#guard sgrParams defaultStyle (styled (.indexed 8) .default 0) = [90]
#guard sgrParams defaultStyle (styled (.indexed 15) .default 0) = [97]
#guard sgrParams defaultStyle (styled (.indexed 16) .default 0) = [38, 5, 16]
#guard sgrParams defaultStyle (styled (.indexed 255) .default 0) = [38, 5, 255]
#guard sgrParams defaultStyle (styled (.rgb 1 2 3) .default 0) = [38, 2, 1, 2, 3]
#guard sgrParams defaultStyle (styled .default (.indexed 1) 0) = [41]
#guard sgrParams defaultStyle (styled .default (.indexed 8) 0) = [100]
#guard sgrParams defaultStyle (styled .default (.indexed 16) 0) = [48, 5, 16]
#guard sgrParams defaultStyle (styled .default (.rgb 4 5 6) 0) = [48, 2, 4, 5, 6]
#guard sgrParams (styled (.indexed 1) .default 0) defaultStyle = []
#guard sgrParams (styled .default (.indexed 1) 0) defaultStyle = []
#guard sgrParams (styled (.indexed 1) .default 0) (styled (.indexed 2) .default 0) = [32]
#guard sgrParams (styled (.indexed 1) .default boldBit) (styled .default .default boldBit) = [39]
#guard sgrParams (styled .default (.indexed 1) 0) (styled .default (.indexed 2) 0) = [42]
#guard sgrParams defaultStyle (styled (.indexed 2) (.indexed 3) (boldBit + underlineBit)) =
  [1, 4, 32, 43]
#guard styleOk defaultStyle
#guard styleOk (styled (.indexed 255) (.rgb 0 0 255) attrMask)
#guard !styleOk (styled (.indexed 256) .default 0)
#guard !styleOk (styled .default .default 64)

end Hemoterm.Style
