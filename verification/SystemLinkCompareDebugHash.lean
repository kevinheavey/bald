import CoreLinkSha

/-! The digests that name a finished file: the content hash of Bald's build IDs
and the checksum of a separate debug file. Bald's hash is written for clarity from a
description that was made for checking it, not from the code that computes it. -/
namespace SystemLink.Debug.Hash

/-! ## Bald's content hash

Each MiB of the file has eight lanes, and lane `i` reads every eighth block of 16
bytes from block `i` on, with one round of AES for each. -/

/-- The product of two polynomials modulo x^8+x^4+x^3+x+1, as in FIPS 197. -/
def product (a b : UInt8) : UInt8 := Id.run do
  let mut a := a
  let mut out := 0
  for i in [:8] do
    if b.toNat.testBit i then out := out ^^^ a
    a := (a <<< 1) ^^^ (if a ≥ 128 then 0x1b else 0)
  return out

/-- The inverse in the field, which is x^254, then the affine transform. -/
def substitute (x : UInt8) : UInt8 :=
  let power := (List.range 7).foldl (fun p _ => product (product p p) x) 1
  let y := product power power
  (List.range 5).foldl (fun out i => out ^^^ (y <<< i.toUInt8 ||| y >>> (8-i.toUInt8))) 0x63

/-- What a byte adds to its column, for the first row. The other rows rotate it. -/
def columns : Array UInt32 := (Array.range 256).map fun i =>
  let x := substitute i.toUInt8
  (product x 2).toUInt32 ||| x.toUInt32 <<< 8 ||| x.toUInt32 <<< 16 ||| (product x 3).toUInt32 <<< 24

structure State where
  (a b c d : UInt32)

@[inline] private def byte (x : UInt32) (i : UInt32) : Nat := ((x >>> (8*i)) &&& 255).toNat
@[inline] private def turn (x n : UInt32) : UInt32 := x <<< n ||| x >>> (32-n)

/-- One round: substitute, shift the rows, mix the columns, add the key. -/
def round (table : Array UInt32) (s key : State) : State :=
  let column := fun (w x y z k : UInt32) =>
    k ^^^ table[byte w 0]! ^^^ turn table[byte x 1]! 8 ^^^ turn table[byte y 2]! 16 ^^^ turn table[byte z 3]! 24
  ⟨column s.a s.b s.c s.d key.a,column s.b s.c s.d s.a key.b,column s.c s.d s.a s.b key.c,column s.d s.a s.b s.c key.d⟩

private def word (b : ByteArray) (p : Nat) : UInt32 :=
  let x := fun i => if h : p+i < b.size then b[p+i].toUInt32 else 0
  x 0 ||| x 1 <<< 8 ||| x 2 <<< 16 ||| x 3 <<< 24

/-- A block of the file, with zeros after its end. -/
private def block (b : ByteArray) (p : Nat) : State := ⟨word b p,word b (p+4),word b (p+8),word b (p+12)⟩

private def rotl (x n : UInt64) : UInt64 := x <<< n ||| x >>> (64-n)

private def mix (x : UInt64) : UInt64 :=
  let a := (x ^^^ x >>> 30)*0xbf58476d1ce4e5b9
  let b := (a ^^^ a >>> 27)*0x94d049bb133111eb
  b ^^^ b >>> 31

private def pi : Array UInt64 := #[0x243f6a8885a308d3,0x13198a2e03707344,0xa4093822299f31d0]
private def step : UInt64 := 0x9e3779b97f4a7c15

def mebibyte := 1048576

def content (b : ByteArray) : ByteArray := Id.run do
  let table := columns
  let mut sums := pi
  for n in [:(b.size+mebibyte-1)/mebibyte] do
    let start := n*mebibyte
    let stop := min b.size (start+mebibyte)
    let seed := step*n.toUInt64
    for lane in [:8] do
      let l := lane.toUInt64
      let lo := pi[0]! ^^^ 0xbf58476d1ce4e5b9*l ^^^ rotl seed (7*l)
      let hi := pi[1]! ^^^ 0x94d049bb133111eb*l ^^^ rotl seed (64-9*l)
      let mut s : State := ⟨lo.toUInt32,(lo >>> 32).toUInt32,hi.toUInt32,(hi >>> 32).toUInt32⟩
      for i in [:(stop-start+127-16*lane)/128] do
        s := round table s (block b (start+16*lane+128*i))
      let tag := step*l ^^^ n.toUInt64 <<< 32
      let halves : List (Nat × UInt64 × UInt64) := [(0,17,(s.a.toUInt64 ||| s.b.toUInt64 <<< 32) ^^^ tag),
        (1,23,(s.c.toUInt64 ||| s.d.toUInt64 <<< 32) ^^^ rotl tag 29)]
      for (i,turn,half) in halves do
        sums := sums.modify ((lane+i)%3) fun x => rotl ((x ^^^ mix half)*0x100000001b3) turn
  -- Each word depends on all three sums and the size.
  let x := mix (sums[0]! ^^^ b.size.toUInt64)
  let y := mix (x ^^^ sums[1]!)
  let first := mix (y ^^^ sums[2]!)
  let second := mix (y ^^^ rotl first 32)
  let words := [first,second,mix (x ^^^ rotl second 32)]
  return ⟨((List.range 20).map fun i => ((words[i/8]!) >>> (8*(i%8)).toUInt64).toUInt8).toArray⟩

/-- SHA-256. For a file of more than one MiB, it is the hash of the hashes of each
MiB, followed by the size of the file. -/
def tree (b : ByteArray) : ByteArray :=
  if b.size ≤ mebibyte then CoreLink.Sha.sha256 b else
    let parts := (List.range ((b.size+mebibyte-1)/mebibyte)).foldl (init := ByteArray.empty) fun out i =>
      out ++ CoreLink.Sha.sha256 (b.extract (i*mebibyte) (min b.size ((i+1)*mebibyte)))
    CoreLink.Sha.sha256 (parts ++ ⟨((List.range 8).map fun i => (b.size/256^i).toUInt8).toArray⟩)

/-! ## The checksum of a debug file -/

private def remainders : Array UInt32 := (Array.range 256).map fun i =>
  (List.range 8).foldl (fun (x : UInt32) _ => if x &&& 1 == 1 then (0xedb88320 : UInt32) ^^^ x >>> 1 else x >>> 1) i.toUInt32

/-- CRC-32 as in zlib, which `.gnu_debuglink` uses. -/
def crc (b : ByteArray) : Nat :=
  let table := remainders
  let rest := b.foldl (fun (x : UInt32) (v : UInt8) => table[((x ^^^ v.toUInt32) &&& 255).toNat]! ^^^ x >>> 8) (0xffffffff : UInt32)
  (rest ^^^ 0xffffffff).toNat

/-! ## Known results -/

/-- The first round of the AES-128 example in FIPS 197. -/
example : let s := round columns ⟨0x30201000,0x70605040,0xb0a09080,0xf0e0d0c0⟩ ⟨0xfd74aad6,0xfa72afd2,0xf178a6da,0xfe76abd6⟩
    (s.a,s.b,s.c,s.d) = (0xe810d889,0x68ce5a85,0xd843182d,0xe48f12cb) := by decide +kernel

end SystemLink.Debug.Hash
