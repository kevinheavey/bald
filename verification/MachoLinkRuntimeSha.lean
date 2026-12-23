import CoreLink

/-! SHA-256, written from FIPS 180-4. The test compares it with another
implementation. -/
namespace MachoLink.Sha

private def constants : Array UInt32 := #[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

private def initial : Array UInt32 := #[
  0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]

private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32-n))

/-- A one bit, zeros, then the length in bits as a big-endian 64-bit number. -/
def pad (m : ByteArray) : ByteArray :=
  let zeros := (119-m.size%64)%64
  let bits := 8*m.size
  (m.push 0x80) ++ ⟨Array.replicate zeros 0⟩ ++ ⟨((List.range 8).map fun i => (bits/256^(7-i)).toUInt8).toArray⟩

/-- The last `n` of the 64 rounds, then the sum with the hash so far. Plain arguments
need no memory, which counts here, as every byte of an image passes through. -/
private def rounds (h w : Array UInt32) : Nat → (a b c d e f g k : UInt32) → Array UInt32
  | 0, a, b, c, d, e, f, g, k => #[h[0]!+a,h[1]!+b,h[2]!+c,h[3]!+d,h[4]!+e,h[5]!+f,h[6]!+g,h[7]!+k]
  | n+1, a, b, c, d, e, f, g, k =>
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let t1 := k+s1+((e &&& f) ^^^ (~~~e &&& g))+constants[63-n]!+w[63-n]!
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let t2 := s0+((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    rounds h w n (t1+t2) a b c (d+t1) e f g

private def block (h : Array UInt32) (m : ByteArray) (p : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.emptyWithCapacity 64
  for i in [:16] do
    let q := p+4*i
    w := w.push (((m.get! q).toUInt32 <<< 24) ||| ((m.get! (q+1)).toUInt32 <<< 16) |||
      ((m.get! (q+2)).toUInt32 <<< 8) ||| (m.get! (q+3)).toUInt32)
  for i in [16:64] do
    let x := w[i-15]!
    let y := w[i-2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.push (w[i-16]!+s0+w[i-7]!+s1)
  return rounds h w 64 h[0]! h[1]! h[2]! h[3]! h[4]! h[5]! h[6]! h[7]!

def sha256 (message : ByteArray) : ByteArray := Id.run do
  let m := pad message
  let mut h := initial
  for i in [:m.size/64] do h := block h m (64*i)
  let mut out := ByteArray.emptyWithCapacity 32
  for x in h do
    out := (((out.push (x >>> 24).toUInt8).push (x >>> 16).toUInt8).push (x >>> 8).toUInt8).push x.toUInt8
  return out

end MachoLink.Sha
