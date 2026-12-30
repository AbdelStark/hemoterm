namespace Hemoterm

def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def shaCh (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def shaMaj (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def shaS0 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def shaS1 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def shaS2 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def shaS3 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def shaK : Array UInt32 :=
  #[
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
  ]

def shaH0 : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def be32 (bytes : List UInt8) (i : Nat) : UInt32 :=
  let b0 := (bytes.getD i 0).toUInt32
  let b1 := (bytes.getD (i + 1) 0).toUInt32
  let b2 := (bytes.getD (i + 2) 0).toUInt32
  let b3 := (bytes.getD (i + 3) 0).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

def shaSchedule (chunk : List UInt8) : Array UInt32 :=
  Id.run do
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [:16] do
      w := w.set! i (be32 chunk (i * 4))
    for i in [16:64] do
      let v := shaS3 (w[i - 2]!) + w[i - 7]! + shaS2 (w[i - 15]!) + w[i - 16]!
      w := w.set! i v
    return w

def shaCompress (hash : Array UInt32) (chunk : List UInt8) : Array UInt32 :=
  Id.run do
    let w := shaSchedule chunk
    let mut a := hash[0]!
    let mut b := hash[1]!
    let mut c := hash[2]!
    let mut d := hash[3]!
    let mut e := hash[4]!
    let mut f := hash[5]!
    let mut g := hash[6]!
    let mut h := hash[7]!
    for i in [:64] do
      let t1 := h + shaS1 e + shaCh e f g + shaK[i]! + w[i]!
      let t2 := shaS0 a + shaMaj a b c
      h := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
    return #[
      hash[0]! + a, hash[1]! + b, hash[2]! + c, hash[3]! + d,
      hash[4]! + e, hash[5]! + f, hash[6]! + g, hash[7]! + h
    ]

def shaLenBytes (bitLen : Nat) : List UInt8 :=
  (List.range 8).map fun i =>
    UInt8.ofNat ((bitLen >>> ((7 - i) * 8)) &&& 0xff)

def shaPad (msg : List UInt8) : List UInt8 :=
  let withMark := msg ++ [0x80]
  let rem := withMark.length % 64
  let zeros := if rem ≤ 56 then 56 - rem else 120 - rem
  withMark ++ List.replicate zeros 0 ++ shaLenBytes (msg.length * 8)

def shaChunksFuel : Nat → Array UInt32 → List UInt8 → Array UInt32
  | 0, hash, _ => hash
  | _, hash, [] => hash
  | fuel + 1, hash, bytes =>
    shaChunksFuel fuel (shaCompress hash (bytes.take 64)) (bytes.drop 64)

def shaChunks (hash : Array UInt32) (bytes : List UInt8) : Array UInt32 :=
  shaChunksFuel (bytes.length + 1) hash bytes

def wordBytes (w : UInt32) : List UInt8 :=
  [ UInt8.ofNat ((w >>> 24).toNat &&& 0xff)
  , UInt8.ofNat ((w >>> 16).toNat &&& 0xff)
  , UInt8.ofNat ((w >>> 8).toNat &&& 0xff)
  , UInt8.ofNat (w.toNat &&& 0xff)
  ]

def sha256 (msg : List UInt8) : List UInt8 :=
  (shaChunks shaH0 (shaPad msg)).toList.flatMap wordBytes

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

def toHex (bytes : List UInt8) : String :=
  String.ofList <| bytes.flatMap fun b =>
    let n := b.toNat
    [hexDigit (n / 16), hexDigit (n % 16)]

def sha256Hex (msg : List UInt8) : String :=
  toHex (sha256 msg)

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

def fromHexChars : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | a :: b :: rest =>
    match hexVal a, hexVal b with
    | some hi, some lo => (fromHexChars rest).map (UInt8.ofNat (hi * 16 + lo) :: ·)
    | _, _ => none

def fromHex (text : String) : Option (List UInt8) :=
  fromHexChars text.toList

#guard sha256Hex [] = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard sha256Hex ("abc".toUTF8.toList) =
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard fromHex "00ff" = some [0, 255]
#guard fromHex "0" = none
#guard fromHex "zz" = none

end Hemoterm
