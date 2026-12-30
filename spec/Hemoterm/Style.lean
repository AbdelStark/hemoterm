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

end Hemoterm.Style
