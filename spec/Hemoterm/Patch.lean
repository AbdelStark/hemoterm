namespace Hemoterm

abbrev Bytes := List UInt8

def maxFileBytes : Nat :=
  8 * 1024 * 1024

def utf8Bytes (text : String) : Bytes :=
  text.toUTF8.toList

def bytesAreText (bytes : Bytes) : Bool :=
  !bytes.contains 0 && (String.fromUTF8? bytes.toByteArray).isSome

inductive FileState where
  | absent
  | present (bytes : Bytes)
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

structure Splice where
  skip : Nat
  old : Bytes
  new : Bytes
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

inductive Change where
  | create (bytes : Bytes)
  | remove (bytes : Bytes)
  | edit (splices : List Splice)
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

structure Patch where
  path : String
  pre : FileState
  post : FileState
  change : Change
  madeDirs : Nat
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

def applySplices : List Splice → Bytes → Option Bytes
  | [], source => some source
  | splice :: rest, source =>
    if splice.skip ≤ source.length ∧
        (source.drop splice.skip).take splice.old.length = splice.old then
      (applySplices rest ((source.drop splice.skip).drop splice.old.length)).map
        (source.take splice.skip ++ splice.new ++ ·)
    else none

def applyChange : Change → FileState → Option FileState
  | .create bytes, .absent => some (.present bytes)
  | .create _, .present _ => none
  | .remove bytes, .present current =>
    if current = bytes then some .absent else none
  | .remove _, .absent => none
  | .edit splices, .present current =>
    (applySplices splices current).map FileState.present
  | .edit _, .absent => none

def Patch.apply (patch : Patch) (state : FileState) : Option FileState :=
  if state = patch.pre then
    match applyChange patch.change state with
    | some next => if next = patch.post then some next else none
    | none => none
  else none

def Splice.inverse (splice : Splice) : Splice :=
  { skip := splice.skip, old := splice.new, new := splice.old }

def Change.inverse : Change → Change
  | .create bytes => .remove bytes
  | .remove bytes => .create bytes
  | .edit splices => .edit (splices.map Splice.inverse)

def Patch.inverse (patch : Patch) : Patch :=
  { path := patch.path
    pre := patch.post
    post := patch.pre
    change := patch.change.inverse
    madeDirs := patch.madeDirs }

def commonPrefixLen : Bytes → Bytes → Nat
  | leftHead :: leftRest, rightHead :: rightRest =>
    if leftHead = rightHead then commonPrefixLen leftRest rightRest + 1 else 0
  | _, _ => 0

def commonSuffixLen (left right : Bytes) : Nat :=
  commonPrefixLen left.reverse right.reverse

def withinLimit (bytes : Bytes) : Bool :=
  bytes.length ≤ maxFileBytes

def stageWrite (path : String) (base : Option Bytes) (content : Bytes) : Option Patch :=
  if !withinLimit content then none
  else
    match base with
    | none =>
      some
        { path := path
          pre := .absent
          post := .present content
          change := .create content
          madeDirs := 0 }
    | some current =>
      if !withinLimit current || current = content then none
      else
        let prefixLen := commonPrefixLen current content
        let leftRest := current.drop prefixLen
        let rightRest := content.drop prefixLen
        let suffixLen := commonSuffixLen leftRest rightRest
        let oldMid := leftRest.take (leftRest.length - suffixLen)
        let newMid := rightRest.take (rightRest.length - suffixLen)
        some
          { path := path
            pre := .present current
            post := .present content
            change := .edit [{ skip := prefixLen, old := oldMid, new := newMid }]
            madeDirs := 0 }

def startsAt (source needle : Bytes) (index : Nat) : Bool :=
  decide (index + needle.length ≤ source.length) &&
    (source.drop index).take needle.length = needle

def findFromFuel (source needle : Bytes) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, index =>
    if startsAt source needle index then some index
    else findFromFuel source needle fuel (index + 1)

def findFrom (source needle : Bytes) (index : Nat) : Option Nat :=
  findFromFuel source needle (source.length + 1) index

def countFromFuel (source needle : Bytes) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, index =>
    let hit := if startsAt source needle index then 1 else 0
    hit + countFromFuel source needle fuel (index + 1)

def countOccurrences (source needle : Bytes) : Nat :=
  countFromFuel source needle (source.length + 1) 0

def editSplicesFuel (needle new : Bytes) : Nat → Bytes → List Splice × Bytes
  | 0, remaining => ([], remaining)
  | fuel + 1, remaining =>
    match findFrom remaining needle 0 with
    | none => ([], remaining)
    | some skip =>
      let rest := (remaining.drop skip).drop needle.length
      let (later, resultRest) := editSplicesFuel needle new fuel rest
      ({ skip := skip, old := needle, new := new } :: later,
        remaining.take skip ++ new ++ resultRest)

def editSplices (source needle new : Bytes) : List Splice × Bytes :=
  editSplicesFuel needle new (source.length + 1) source

def stageEdit (path : String) (base old new : Bytes) (all : Bool) : Option Patch :=
  if old.isEmpty || old = new then none
  else if !bytesAreText base || !bytesAreText old || !bytesAreText new then none
  else if !withinLimit base then none
  else
    let count := countOccurrences base old
    if count = 0 then none
    else if !all && count ≠ 1 then none
    else
      let (splices, content) :=
        if all then editSplices base old new
        else
          match findFrom base old 0 with
          | none => ([], base)
          | some skip =>
            ([{ skip := skip, old := old, new := new }],
              base.take skip ++ new ++ (base.drop skip).drop old.length)
      if content = base || !withinLimit content then none
      else
        some
          { path := path
            pre := .present base
            post := .present content
            change := .edit splices
            madeDirs := 0 }

def helloPatch : Patch :=
  { path := "a.txt"
    pre := .present (utf8Bytes "hello")
    post := .present (utf8Bytes "hallo")
    change := .edit [{ skip := 1, old := utf8Bytes "e", new := utf8Bytes "a" }]
    madeDirs := 0 }

#guard helloPatch.apply (.present (utf8Bytes "hello")) = some (.present (utf8Bytes "hallo"))
#guard helloPatch.apply (.present (utf8Bytes "hxllo")) = none
#guard helloPatch.inverse.apply (.present (utf8Bytes "hallo")) = some (.present (utf8Bytes "hello"))
#guard
  match stageWrite "a.txt" (some (utf8Bytes "hello")) (utf8Bytes "hallo") with
  | some patch =>
    patch.apply (.present (utf8Bytes "hello")) = some (.present (utf8Bytes "hallo"))
  | none => false
#guard
  match stageWrite "new.txt" none (utf8Bytes "hello") with
  | some patch => patch.apply .absent = some (.present (utf8Bytes "hello"))
  | none => false
#guard (stageWrite "a.txt" (some (utf8Bytes "hello")) (utf8Bytes "hello")).isNone
#guard
  match stageEdit "a.txt" (utf8Bytes "hello world") (utf8Bytes "world") (utf8Bytes "there") false with
  | some patch =>
    patch.apply (.present (utf8Bytes "hello world")) = some (.present (utf8Bytes "hello there"))
  | none => false
#guard (stageEdit "a.txt" (utf8Bytes "aaa") (utf8Bytes "aa") (utf8Bytes "b") false).isNone
#guard
  match stageEdit "a.txt" (utf8Bytes "aaa") (utf8Bytes "aa") (utf8Bytes "b") true with
  | some patch =>
    patch.apply (.present (utf8Bytes "aaa")) = some (.present (utf8Bytes "ba"))
  | none => false
#guard (stageEdit "a.txt" (utf8Bytes "hello") (utf8Bytes "z") (utf8Bytes "y") false).isNone
#guard (stageEdit "a.txt" (utf8Bytes "hello") (utf8Bytes "") (utf8Bytes "y") false).isNone
#guard (stageEdit "a.txt" [0] (utf8Bytes "a") (utf8Bytes "b") false).isNone
#guard countOccurrences (utf8Bytes "aaa") (utf8Bytes "aa") = 2

end Hemoterm
