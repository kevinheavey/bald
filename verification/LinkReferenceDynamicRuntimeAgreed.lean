import LinkReferenceDynamicRuntimeBindings
import LinkReferenceDynamicRuntimeInitializerProofs
import LinkReferenceDynamicRuntimeLibraryProofs
import LinkReferenceDynamicRuntimeLibraryTlsProofs
import LinkReferenceDynamicRuntimeProperties
import LinkReferenceDynamicRuntimeRoutineProofs

/-! What the comparison of a profile says of the libraries on both sides. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application
open Relr.Dynamic
open Relr.Dynamic.Runtime (Record)
variable {x : Subject} {b : ByteArray} {p : Pair x b}

theorem Library.sameImports (h : Agreement p) : Library.Matches h.left h.right ∧ Library.Matches h.right h.left :=
  ⟨Library.matched _ _ h.imports.1,Library.matched _ _ h.imports.2⟩

open Initializers in
theorem Initializers.sameCallbacks (a : Agreement p) : (sites a.left).length = (sites a.right).length ∧
    ∀ (i : Nat) l, (sites a.left)[i]? = some l →
      ∃ r k, (sites a.right)[i]? = some r ∧ Resolved a.left l k ∧ Resolved a.right r k := paired a.callbacks

open Routines in
theorem Routines.sameProvider (a : Agreement p) {o : Mixed.Image} {i : Nat} (row : (providers a.left)[i]? = some o) :
    ∃ t, (providers a.right)[i]? = some t ∧ Equivalent o t := provided a.routines row

open Routines in
theorem Routines.loadedPair (cert : Agreement p) {o t : Mixed.Image} {i : Nat} (left : (providers cert.left)[i]? = some o)
    (right : (providers cert.right)[i]? = some t) (changed : o.src.bytes ≠ t.src.bytes)
    {rs : List Record} (rows : Runtime.records o = .ok rs) {init : Bool} {j : Nat}
    {a : Record} (row : (slots ⟨o,rs⟩ init)[j]? = some a) (kind : a.kind = 8) :
    ∃ ts d, Runtime.records t = .ok ts ∧ (slots ⟨t,ts⟩ init)[j]? = some d ∧
      Corresponds ⟨o,rs⟩ ⟨t,ts⟩ a.addend d.addend ∧
      WordAt cert.left.batches.flatten o a ∧ WordAt cert.right.batches.flatten t d :=
  loaded cert.routines left right changed rows row kind

theorem PrivateTls.both (c : Agreement p) :
    PrivateTls.Preserved c.left.libs c.right.libs ∧ PrivateTls.Preserved c.right.libs c.left.libs :=
  ⟨PrivateTls.preserved c.privateTls.1,PrivateTls.preserved c.privateTls.2⟩

theorem sameProperties (ok : Agreement p) {o : Mixed.Image} {i : Nat} (row : ok.left.libs[i]? = some o) :
    ∃ other rows, ok.right.libs[i]? = some other ∧ o.dir.soname = other.dir.soname ∧
      Published o rows ∧ Published other rows := properties ok.properties row

end LinkReference.Dynamic.RuntimeCompare.Application
