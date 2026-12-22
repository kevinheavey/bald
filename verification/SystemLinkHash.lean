import SystemLinkOptions

/-! SHA-1, used only to give each output its own build ID. -/
namespace SystemLink.Sha1

private def rotate (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32-n))

def digest (b : ByteArray) : ByteArray := Id.run do
  let bits := b.size*8
  let mut m := b.push 0x80
  for _ in [:(120-m.size%64)%64] do m := m.push 0
  for i in [:8] do m := m.push (bits / 256^(7-i)).toUInt8
  let mut h0 : UInt32 := 0x67452301
  let mut h1 : UInt32 := 0xefcdab89
  let mut h2 : UInt32 := 0x98badcfe
  let mut h3 : UInt32 := 0x10325476
  let mut h4 : UInt32 := 0xc3d2e1f0
  for block in [:m.size/64] do
    let mut w : Array UInt32 := Array.emptyWithCapacity 80
    for i in [:16] do
      let p := block*64+4*i
      w := w.push ((m[p]!.toUInt32 <<< 24) ||| (m[p+1]!.toUInt32 <<< 16) |||
        (m[p+2]!.toUInt32 <<< 8) ||| m[p+3]!.toUInt32)
    for i in [16:80] do
      w := w.push (rotate (w[i-3]! ^^^ w[i-8]! ^^^ w[i-14]! ^^^ w[i-16]!) 1)
    let mut a := h0
    let mut c := h1
    let mut d := h2
    let mut e := h3
    let mut f := h4
    for i in [:80] do
      let (g,k) : UInt32 × UInt32 :=
        if i < 20 then ((c &&& d) ||| (~~~c &&& e),0x5a827999)
        else if i < 40 then (c ^^^ d ^^^ e,0x6ed9eba1)
        else if i < 60 then ((c &&& d) ||| (c &&& e) ||| (d &&& e),0x8f1bbcdc)
        else (c ^^^ d ^^^ e,0xca62c1d6)
      let t := rotate a 5 + g + f + k + w[i]!
      f := e
      e := d
      d := rotate c 30
      c := a
      a := t
    h0 := h0+a
    h1 := h1+c
    h2 := h2+d
    h3 := h3+e
    h4 := h4+f
  let mut out := ByteArray.empty
  for h in [h0,h1,h2,h3,h4] do
    for i in [:4] do out := out.push (h.toNat / 256^(3-i)).toUInt8
  return out

#guard digest "abc".toUTF8 == ⟨#[0xa9,0x99,0x3e,0x36,0x47,0x06,0x81,0x6a,0xba,0x3e,
  0x25,0x71,0x78,0x50,0xc2,0x6c,0x9c,0xd0,0xd8,0x9d]⟩

end SystemLink.Sha1
