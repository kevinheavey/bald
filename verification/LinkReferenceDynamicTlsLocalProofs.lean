import LinkReferenceDynamicTlsLibraryProofs
import LinkReferenceDynamicTlsConsumerProofs

/-! A shared object may use ordinary bindings, imported TLS, and its own
module. Each local access reaches its own private tuple, through
either resolver convention. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Elf.Objects Relr.Dynamic.PltX86
open Relr.Dynamic.Runtime (Record records Config Modules lower word)
open Relr.Dynamic.Tls (Block dtpmod dtpoff gd template)
open TlsUse (loader resolverName viaGot)

variable {x : Image} {b : ByteArray} {u : Access}

/-- The exact input rows include the call kind, offset and addend.
Only the LD form changes size for an indirect call. -/
theorem input_exact {f : FileInfo} {gs : List Batch.Group} {text : Section}
    {locate : Objects.Symbol → Except String Location} {rs : List Record}
    {helper : Nat} {us : List Access} (ok : accesses b f gs text locate rs helper = .ok us) :
    rs = us.flatMap (·.input helper) ∧
    us.Pairwise (fun a b => a.stop ≤ b.start ∨ b.stop ≤ a.start) := by
  unfold accesses at ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,paired,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,disjoint,ok⟩ := LinkObjects.bind_read ok
  cases ok
  exact ⟨beq_iff_eq.mp (LinkObjects.checked paired),of_decide_eq_true (LinkObjects.checked disjoint)⟩

end LinkReference.Dynamic.TlsLocal
