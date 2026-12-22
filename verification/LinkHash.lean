/-! SHA-1 and MD5, used only to name an output file. -/
namespace LinkHash

private def word (big : Bool) (b : ByteArray) (p : Nat) : UInt32 :=
  let x := fun i => (b.get! (p+i)).toUInt32
  if big then x 0 <<< 24 ||| x 1 <<< 16 ||| x 2 <<< 8 ||| x 3
  else x 3 <<< 24 ||| x 2 <<< 16 ||| x 1 <<< 8 ||| x 0

private def bytes (big : Bool) (n : Nat) (v : Nat) : ByteArray :=
  ⟨(Array.range n).map fun i => (v/256^(if big then n-1-i else i)).toUInt8⟩

/-- The input, one marker bit, zeros and the bit count in 64-byte blocks. -/
private def padded (big : Bool) (b : ByteArray) : ByteArray :=
  let zeros := (119-b.size%64)%64
  b ++ (ByteArray.mk #[0x80] ++ ⟨Array.replicate zeros 0⟩) ++ bytes big 8 (8*b.size)

private def rotate (x : UInt32) (n : UInt32) := x <<< n ||| x >>> (32-n)

def sha1 (b : ByteArray) : ByteArray := Id.run do
  let m := padded true b
  let mut (a0,b0,c0,d0,e0) : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
    (0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0)
  let mut w : Array UInt32 := Array.replicate 80 0
  for block in [:m.size/64] do
    for i in [:16] do w := w.set! i (word true m (64*block+4*i))
    for i in [16:80] do w := w.set! i (rotate (w[i-3]! ^^^ w[i-8]! ^^^ w[i-14]! ^^^ w[i-16]!) 1)
    let mut (a,b,c,d,e) := (a0,b0,c0,d0,e0)
    for i in [:80] do
      let (f,k) : UInt32 × UInt32 :=
        if i < 20 then ((b &&& c) ||| (~~~b &&& d),0x5a827999)
        else if i < 40 then (b ^^^ c ^^^ d,0x6ed9eba1)
        else if i < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d),0x8f1bbcdc)
        else (b ^^^ c ^^^ d,0xca62c1d6)
      (a,b,c,d,e) := (rotate a 5+f+e+k+w[i]!,a,rotate b 30,c,d)
    (a0,b0,c0,d0,e0) := (a0+a,b0+b,c0+c,d0+d,e0+e)
  return [a0,b0,c0,d0,e0].foldl (fun out x => out ++ bytes true 4 x.toNat) .empty

private def table : Array UInt32 := #[
    0xd76aa478,0xe8c7b756,0x242070db,0xc1bdceee,0xf57c0faf,0x4787c62a,0xa8304613,0xfd469501,
    0x698098d8,0x8b44f7af,0xffff5bb1,0x895cd7be,0x6b901122,0xfd987193,0xa679438e,0x49b40821,
    0xf61e2562,0xc040b340,0x265e5a51,0xe9b6c7aa,0xd62f105d,0x02441453,0xd8a1e681,0xe7d3fbc8,
    0x21e1cde6,0xc33707d6,0xf4d50d87,0x455a14ed,0xa9e3e905,0xfcefa3f8,0x676f02d9,0x8d2a4c8a,
    0xfffa3942,0x8771f681,0x6d9d6122,0xfde5380c,0xa4beea44,0x4bdecfa9,0xf6bb4b60,0xbebfbc70,
    0x289b7ec6,0xeaa127fa,0xd4ef3085,0x04881d05,0xd9d4d039,0xe6db99e5,0x1fa27cf8,0xc4ac5665,
    0xf4292244,0x432aff97,0xab9423a7,0xfc93a039,0x655b59c3,0x8f0ccc92,0xffeff47d,0x85845dd1,
    0x6fa87e4f,0xfe2ce6e0,0xa3014314,0x4e0811a1,0xf7537e82,0xbd3af235,0x2ad7d2bb,0xeb86d391]

private def shifts : Array UInt32 := #[7,12,17,22,5,9,14,20,4,11,16,23,6,10,15,21]

def md5 (b : ByteArray) : ByteArray := Id.run do
  let m := padded false b
  let mut (a0,b0,c0,d0) : UInt32 × UInt32 × UInt32 × UInt32 := (0x67452301,0xefcdab89,0x98badcfe,0x10325476)
  for block in [:m.size/64] do
    let mut (a,b,c,d) := (a0,b0,c0,d0)
    for i in [:64] do
      let (f,g) :=
        if i < 16 then ((b &&& c) ||| (~~~b &&& d),i)
        else if i < 32 then ((d &&& b) ||| (~~~d &&& c),(5*i+1)%16)
        else if i < 48 then (b ^^^ c ^^^ d,(3*i+5)%16)
        else (c ^^^ (b ||| ~~~d),(7*i)%16)
      let x := a+f+table[i]!+word false m (64*block+4*g)
      (a,b,c,d) := (d,b+rotate x shifts[i/16*4+i%4]!,b,c)
    (a0,b0,c0,d0) := (a0+a,b0+b,c0+c,d0+d)
  return [a0,b0,c0,d0].foldl (fun out x => out ++ bytes false 4 x.toNat) .empty

def hex (b : ByteArray) : String :=
  let digit := fun (n : Nat) => "0123456789abcdef".toList.getD n '0'
  String.ofList (b.data.toList.flatMap fun x => [digit (x.toNat/16),digit (x.toNat%16)])

#guard hex (sha1 "abc".toUTF8) == "a9993e364706816aba3e25717850c26c9cd0d89d"
#guard hex (sha1 .empty) == "da39a3ee5e6b4b0d3255bfef95601890afd80709"
#guard hex (sha1 ⟨Array.replicate 56 97⟩) == "c2db330f6083854c99d4b5bfb6e8f29f201be699"
#guard hex (md5 "abc".toUTF8) == "900150983cd24fb0d6963f7d28e17f72"
#guard hex (md5 ⟨Array.replicate 119 97⟩) == "8a7bd0732ed6a28ce75f6dabc90e1613"

end LinkHash
