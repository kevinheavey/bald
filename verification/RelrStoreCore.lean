import RelrCodec

/-!
Byte-level semantics of an ELF write queue. Offsets refer to the physical
file, including bytes outside the published table. The file length is an
explicit parameter to admission. Values outside that length are arbitrary.
-/
namespace Relr.Store

abbrev File := Nat → Nat

structure Write where
  offset : Nat
  bytes : List Nat
  deriving DecidableEq

def read (f : File) (offset len : Nat) : List Nat :=
  (List.range len).map fun i => f (offset + i)

def applyWrite (f : File) (a : Write) : File := fun p =>
  if a.offset ≤ p then a.bytes[p - a.offset]?.getD (f p) else f p

def queue (f : File) (as : List Write) := as.foldl applyWrite f

/-- Atomic *preflight* policy. The lower-level store can make partial
progress before an error. Its success theorem requires valid ranges. -/
def commit (size : Nat) (f : File) (as : List Write) : File × Bool :=
  if as.all (fun a => decide (a.offset + a.bytes.length ≤ size)) then (queue f as, true)
  else (f, false)

end Relr.Store

namespace Relr.FileHistory

open Store

def word (w : Nat) (be : Bool) (o x : Nat) : Write :=
  ⟨o, order be (octets w x)⟩

end Relr.FileHistory
