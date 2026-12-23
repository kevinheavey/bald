import LinkReferenceDynamicTlsLibrary

/-! The executable bytes and metadata read during runtime comparison
must survive all loader writes, including the complete COPY extent. -/
namespace LinkReference.Dynamic.TlsCompare
open Relr.Elf Relr.Dynamic.PltX86
open Relr.Dynamic.Mixed (Image)

def initial (o : Image) := Relr.Dynamic.memory o.src o.dir

def Target (o : Image) (p dst : Nat) :=
  fits dst (p+4) ∧ peek 4 (initial o) p = disp dst (p+4)

/-- ENDBR64 precedes the jump in a split x86-64 PLT. -/
def opcode (m : Relr.Store.File) (p : Nat) := if peek 4 m p == 0xfa1e0ff3 then p+4 else p

end LinkReference.Dynamic.TlsCompare
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Mapping
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record permission)

def width (o : Image) (r : Record) :=
  if r.padding then 0 else if r.kind == 5 then o.size r.index else TlsUse.width r

def Stable (o : Image) (rs : List Record) (p n : Nat) :=
  ∀ r ∈ rs, r.offset + width o r ≤ p ∨ p+n ≤ r.offset

def Mapped (o : Image) (rs : List Record) (p n : Nat) :=
  p+n < 2^64 ∧ (mapRange o.dir.ss o.src.bytes.size p n).isSome = true ∧ Stable o rs p n

def Code (o : Image) (rs : List Record) (p n : Nat) :=
  permission o p n 0 = true ∧ permission o p n 1 = false ∧ Mapped o rs p n

instance (o rs p n) : Decidable (Stable o rs p n) := by unfold Stable; infer_instance
instance (o rs p n) : Decidable (Mapped o rs p n) := by unfold Mapped; infer_instance
instance (o rs p n) : Decidable (Code o rs p n) := by unfold Code; infer_instance

end LinkReference.Dynamic.RuntimeCompare
