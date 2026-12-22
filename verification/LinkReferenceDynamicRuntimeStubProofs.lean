import LinkReferenceDynamicRuntimeEntryProofs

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

namespace RuntimeCompare

theorem descriptorStub {x : Subject} {b : ByteArray} {s : Scan x b} {p : Nat}
    (code : s.obj.dir.ts.lookup TlsStub.plt = some p) :
    ∃ g slot, s.obj.dir.ts.lookup 3 = some g ∧ s.obj.dir.ts.lookup TlsStub.got = some slot ∧
      TlsStub.Reserved s.obj s.rows (width s.obj) slot 8 ∧
      (∃ r ∈ s.rows, r.kind = 36 ∧ r.plt = true) ∧
      ∀ (t : Schedule s) (calls : List Call) (bias rax : Nat) (mem : Nat → Nat) (stk : List Nat),
        invoke (read (t.mem calls) p 16) (bias+p) rax mem stk =
          (mem (bias+slot),rax,mem (bias+(g+8))::stk) := by
  obtain ⟨g,slot,hg,hs,stub⟩ := TlsStub.claimed s.valid.2.2.2.2.1 code
  obtain ⟨rel,_,_,_,free,a,b,bytes,_,saved,_⟩ := stub
  refine ⟨g,slot,hg,hs,saved,rel,?_⟩
  intro t calls bias rax mem stk
  have stable : Stable s.obj s.rows p 16 := free.2.2
  have actual := (preserved t calls stable (Nat.le_refl _) (Nat.le_refl _)).trans bytes
  rw [actual]
  exact descriptorCall bias rax a b mem stk

end RuntimeCompare
end LinkReference.Dynamic
