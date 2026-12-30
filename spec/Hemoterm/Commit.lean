import Hemoterm.Patch

namespace Hemoterm

inductive Recovery where
  | commitRecovered
  | abortCrash
  | abortUnknown
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

def recover (pre post current : FileState) : Recovery :=
  if current = post then .commitRecovered
  else if current = pre then .abortCrash
  else .abortUnknown

#guard recover (.present (utf8Bytes "hello")) (.present (utf8Bytes "hallo"))
    (.present (utf8Bytes "hallo")) = .commitRecovered
#guard recover (.present (utf8Bytes "hello")) (.present (utf8Bytes "hallo"))
    (.present (utf8Bytes "hello")) = .abortCrash
#guard recover (.present (utf8Bytes "hello")) (.present (utf8Bytes "hallo"))
    (.present (utf8Bytes "other")) = .abortUnknown
#guard recover .absent (.present (utf8Bytes "hello")) .absent = .abortCrash
#guard recover .absent (.present (utf8Bytes "hello")) (.present (utf8Bytes "hello")) =
    .commitRecovered

end Hemoterm
