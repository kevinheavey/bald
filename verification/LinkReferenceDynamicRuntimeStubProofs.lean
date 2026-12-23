import LinkReferenceDynamicRuntimeCallbacks

/-! Connect the descriptor instruction semantics to a particular image.
Loader-owned words are supplied at the time of the call, independently
of the order in which ordinary relocations have been installed. -/
namespace LinkReference.Dynamic
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Call Record)
open Relr.Dynamic.PltExtra (invoke descriptorCall)
open Relr.Store (read)

theorem TlsStub.claimed {o : Image} {rs : List Record} {width : Record → Nat} {p : Nat}
    (valid : Valid o rs width) (code : o.dir.ts.lookup plt = some p) :
    ∃ g slot, o.dir.ts.lookup 3 = some g ∧ o.dir.ts.lookup got = some slot ∧
      Trampoline o rs width p g slot := by
  have h := valid.2
  cases q : o.dir.ts.lookup got with
  | none => simp only [code,q] at h
  | some slot =>
    simp only [code,q] at h
    obtain ⟨g,hg,stub⟩ := h
    exact ⟨g,slot,hg,rfl,stub⟩

end LinkReference.Dynamic
