import LinkReferenceDynamicExtended
import LinkReferenceDynamicCopyAlias

/-! The room that a program sets aside for a copied variable. -/
namespace LinkReference.Dynamic.Copies
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Entry)

def Reservation (o : Image) (p n : Nat) :=
  ∃ s ∈ o.dir.ss.indexed, s.2.kind = 1 ∧ s.2.vaddr+s.2.filesz ≤ p ∧
    p+n ≤ s.2.vaddr+s.2.memsz ∧ Protection.flags o.src.bytes s.1 = 6

instance (o p n) : Decidable (Reservation o p n) := by
  unfold Reservation
  infer_instance

end LinkReference.Dynamic.Copies
