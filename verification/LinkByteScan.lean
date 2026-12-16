/-! Keep the byte scan independent of the proof modules so Lean can compile
it to native code on its own. LinkStoresReplay checks the specialization
against the file reader used by the store proofs. -/
namespace LinkByteScan

/-- Check interval membership only where bytes changed. -/
def scan (initial output : Nat → Nat) (touched : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => if output n == initial n || touched n then scan initial output touched n else false

/-- Model zero extension when the output grows. -/
private def byteAt (data : ByteArray) (p : Nat) : Nat :=
  if h : p < data.size then (data.get ⟨p,h⟩).toNat else 0

def scanBytes (initial output : ByteArray) (touched : Nat → Bool) : Bool :=
  scan (byteAt initial) (byteAt output) touched output.size

/-- Use the same array equality as the interpreted publisher. -/
def sameBytes (a b : ByteArray) : Bool := a.data == b.data

end LinkByteScan
