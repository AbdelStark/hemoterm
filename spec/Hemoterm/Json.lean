import Hemoterm.Sha256

namespace Hemoterm

inductive Json where
  | null
  | bool (value : Bool)
  | num (value : Int)
  | str (value : String)
  | arr (items : List Json)
  | obj (fields : List (String × Json))
  deriving Repr, BEq

def jsonSkip (fuel : Nat) (chars : List Char) : List Char :=
  match fuel, chars with
  | 0, _ => chars
  | _, [] => []
  | fuel + 1, c :: rest =>
    if c = ' ' || c = '\n' || c = '\r' || c = '\t' then jsonSkip fuel rest
    else c :: rest

def jsonEscape (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else if c = '\t' then ['\\', 't']
  else if c.toNat < 0x20 then
    let n := c.toNat
    ['\\', 'u', '0', '0', hexDigit (n / 16), hexDigit (n % 16)]
  else [c]

def jsonPrintString (text : String) : String :=
  String.ofList ('"' :: text.toList.flatMap jsonEscape ++ ['"'])

def jsonPrintInt (n : Int) : String :=
  if n < 0 then "-" ++ toString n.natAbs else toString n.natAbs

mutual
  def jsonPrint : Json → String
    | .null => "null"
    | .bool true => "true"
    | .bool false => "false"
    | .num n => jsonPrintInt n
    | .str s => jsonPrintString s
    | .arr items => "[" ++ jsonPrintList items ++ "]"
    | .obj fields => "{" ++ jsonPrintFields fields ++ "}"

  def jsonPrintList : List Json → String
    | [] => ""
    | [item] => jsonPrint item
    | item :: rest => jsonPrint item ++ "," ++ jsonPrintList rest

  def jsonPrintFields : List (String × Json) → String
    | [] => ""
    | [(key, value)] => jsonPrintString key ++ ":" ++ jsonPrint value
    | (key, value) :: rest =>
      jsonPrintString key ++ ":" ++ jsonPrint value ++ "," ++ jsonPrintFields rest
end

def jsonParseHex4 (a b c d : Char) : Option Nat :=
  match hexVal a, hexVal b, hexVal c, hexVal d with
  | some va, some vb, some vc, some vd =>
    some (va * 4096 + vb * 256 + vc * 16 + vd)
  | _, _, _, _ => none

def jsonParseStringFuel : Nat → List Char → Option (String × List Char)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, c :: rest =>
    if c = '"' then some ("", rest)
    else if c = '\\' then
      match rest with
      | [] => none
      | e :: rest' =>
        let decoded : Option Char :=
          if e = '"' then some '"'
          else if e = '\\' then some '\\'
          else if e = '/' then some '/'
          else if e = 'n' then some '\n'
          else if e = 'r' then some '\r'
          else if e = 't' then some '\t'
          else if e = 'b' then some (Char.ofNat 8)
          else if e = 'f' then some (Char.ofNat 12)
          else none
        match e, rest' with
        | 'u', a :: b :: c :: d :: rest'' =>
          match jsonParseHex4 a b c d with
          | some n =>
            if n.isValidChar then
              match jsonParseStringFuel fuel rest'' with
              | some (text, tail) => some (String.singleton (Char.ofNat n) ++ text, tail)
              | none => none
            else none
          | none => none
        | _, _ =>
          match decoded with
          | some ch =>
            match jsonParseStringFuel fuel rest' with
            | some (text, tail) => some (String.singleton ch ++ text, tail)
            | none => none
          | none => none
    else if c.toNat < 0x20 then none
    else
      match jsonParseStringFuel fuel rest with
      | some (text, tail) => some (String.singleton c ++ text, tail)
      | none => none

def jsonParseNatFuel : Nat → Nat → List Char → Option (Nat × List Char)
  | 0, _, _ => none
  | _, n, [] => some (n, [])
  | fuel + 1, n, c :: rest =>
    if '0' ≤ c && c ≤ '9' then jsonParseNatFuel fuel (n * 10 + (c.toNat - '0'.toNat)) rest
    else some (n, c :: rest)

def jsonParseNumber (chars : List Char) : Option (Int × List Char) :=
  match chars with
  | [] => none
  | '-' :: rest =>
    match rest with
    | d :: _ =>
      if '0' ≤ d && d ≤ '9' then
        match jsonParseNatFuel (rest.length + 1) 0 rest with
        | some (n, tail) => some (Int.negOfNat n, tail)
        | none => none
      else none
    | [] => none
  | d :: _ =>
    if '0' ≤ d && d ≤ '9' then
      match jsonParseNatFuel (chars.length + 1) 0 chars with
      | some (n, tail) => some (Int.ofNat n, tail)
      | none => none
    else none

mutual
  def jsonParseFuel : Nat → List Char → Option (Json × List Char)
    | 0, _ => none
    | fuel + 1, chars =>
      match jsonSkip (chars.length + 1) chars with
      | [] => none
      | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.null, rest)
      | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.bool true, rest)
      | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.bool false, rest)
      | '"' :: rest =>
        match jsonParseStringFuel (rest.length + 1) rest with
        | some (text, tail) => some (.str text, tail)
        | none => none
      | '[' :: rest => jsonParseArray fuel rest []
      | '{' :: rest => jsonParseObject fuel rest []
      | rest =>
        match jsonParseNumber rest with
        | some (n, tail) => some (.num n, tail)
        | none => none

  def jsonParseArray : Nat → List Char → List Json → Option (Json × List Char)
    | 0, _, _ => none
    | fuel + 1, chars, acc =>
      match jsonSkip (chars.length + 1) chars with
      | ']' :: rest => some (.arr acc.reverse, rest)
      | rest =>
        match jsonParseFuel fuel rest with
        | none => none
        | some (item, tail) =>
          match jsonSkip (tail.length + 1) tail with
          | ',' :: rest' => jsonParseArray fuel rest' (item :: acc)
          | ']' :: rest' => some (.arr (item :: acc).reverse, rest')
          | _ => none

  def jsonParseObject : Nat → List Char → List (String × Json) → Option (Json × List Char)
    | 0, _, _ => none
    | fuel + 1, chars, acc =>
      match jsonSkip (chars.length + 1) chars with
      | '}' :: rest => some (.obj acc.reverse, rest)
      | '"' :: rest =>
        match jsonParseStringFuel (rest.length + 1) rest with
        | none => none
        | some (key, tail) =>
          match jsonSkip (tail.length + 1) tail with
          | ':' :: rest' =>
            match jsonParseFuel fuel rest' with
            | none => none
            | some (value, tail') =>
              match jsonSkip (tail'.length + 1) tail' with
              | ',' :: rest'' => jsonParseObject fuel rest'' ((key, value) :: acc)
              | '}' :: rest'' => some (.obj ((key, value) :: acc).reverse, rest'')
              | _ => none
          | _ => none
      | _ => none
end

def jsonParse (text : String) : Option Json :=
  let chars := text.toList
  match jsonParseFuel (chars.length * 4 + 8) chars with
  | some (value, rest) =>
    if (jsonSkip (rest.length + 1) rest).isEmpty then some value else none
  | none => none

def jsonField (value : Json) (key : String) : Option Json :=
  match value with
  | .obj fields => fields.findSome? fun field => if field.1 = key then some field.2 else none
  | _ => none

def jsonNat (value : Json) : Option Nat :=
  match value with
  | .num n => if n ≥ 0 then some n.toNat else none
  | _ => none

def jsonBool (value : Json) : Option Bool :=
  match value with
  | .bool b => some b
  | _ => none

def jsonStr (value : Json) : Option String :=
  match value with
  | .str s => some s
  | _ => none

def jsonArr (value : Json) : Option (List Json) :=
  match value with
  | .arr items => some items
  | _ => none

def jsonObj (value : Json) : Option (List (String × Json)) :=
  match value with
  | .obj fields => some fields
  | _ => none

def jsonIsNull (value : Json) : Bool :=
  match value with
  | .null => true
  | _ => false

#guard jsonParse "{\"a\":1,\"b\":[true,null]}" == some (.obj [("a", .num 1), ("b", .arr [.bool true, .null])])
#guard jsonPrint (.obj [("a", .num 1), ("b", .str "x")]) == "{\"a\":1,\"b\":\"x\"}"
#guard jsonParse "  [1, 2] " == some (.arr [.num 1, .num 2])
#guard jsonParse "{" == none
#guard jsonParse "1 2" == none

end Hemoterm
