import LinkReferenceRiscVFields

/-! Register effects of the integer additions, subtractions and moves
that the compiler can schedule inside a relaxed address calculation. -/
namespace LinkReference.RiscV.Arithmetic

structure Registers where
  dest : Nat
  left : Nat
  right : Nat

/-- Use x0 for the unused source of a move or immediate operation.
The upper halfword of a compressed instruction can contain the next
instruction and must not participate in its decoding. -/
def decode (compressed : Bool) (w : Nat) : Option Registers := do
  let d := w / 128 % 32
  if w % 4 == 3 then
    let op := w &&& 0x707f
    let a := w / 32768 % 32
    if op == 0x13 || op == 0x1b then return ⟨d,a,0⟩
    guard ((op == 0x33 || op == 0x3b) && (w / 2^25 == 0 || w / 2^25 == 32))
    return ⟨d,a,w / 2^20 % 32⟩
  guard compressed
  let c := w % 65536
  let op := c &&& 0xe003
  if op == 1 || op == 0x2001 then return ⟨d,d,0⟩
  if op == 0x8002 then
    let b := c / 4 % 32
    guard (b != 0)
    return ⟨d,if c / 4096 % 2 == 0 then 0 else d,b⟩
  guard ([0x8c01,0x9c01,0x9c21].contains (c &&& 0xfc63))
  let a := 8 + c / 128 % 8
  return ⟨a,a,8 + c / 4 % 8⟩

def independent (compressed : Bool) (rd inst : Nat) :=
  (decode compressed inst).any fun r =>
    r.dest != 0 && r.dest != 3 && r.dest != rd && r.left != rd && r.right != rd

end LinkReference.RiscV.Arithmetic
