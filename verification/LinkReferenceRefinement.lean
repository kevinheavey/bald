import LinkReferenceKernel
import LinkReferenceRuntime

/-! The exact contract exported to the generated-code proof, instantiated
with a live relocation of either an independently constructed file or a
validated one. Both results concern the bytes at the virtual location. -/
namespace LinkReference
open LinkObjects LinkResolve LinkPlan LinkLayout

def operand (l : Layout) (sectionSize : Nat) (a : Site) : Operand :=
  let base := atId l a.owner
  ⟨a.kind,base.file,sectionSize,base.address,a.offset,a.addend⟩

variable {j : Job} {b : ByteArray} {l : Layout} {a : Site} {k : Nat}

theorem has_winner {s : Source} {out : Output} (ok : Correct s out)
    (live : a ∈ sites s (oracle s.input)) (named : a.key = some k) :
    a.kind ≠ .literal ∧ ∃ d, oracle s.input k = some d := by
  have covered' := (Bool.and_eq_true _ _).mp ok.placed
  have h := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp covered'.2 a live)).2
  rw [named] at h
  cases win : oracle s.input k with
  | none => simp [win] at h
  | some d =>
    exact ⟨by simpa using ((Bool.and_eq_true _ _).mp h).1,d,rfl⟩

/-- The first-strong contract includes duplicate and range diagnostics.
A successful link rules both out at every live symbolic use. -/
theorem relocation (ok : Implements j l b) (scope : Supported j)
    {os : List Object} (trace : Trace j.source.input.regular j.source.input.archive os)
    (active : Active j.source os a) (named : a.key = some k) :
    a.kind ≠ .literal ∧ ∃ p ∈ j.parts, p.block.id = a.owner ∧ a.offset + a.kind.form.width ≤ p.size ∧
      ∃ w, (operand l p.size a).relocate (ordered os k) (targetFor l a.kind) = .resolved (some w) ∧
        w.offset = (atId l a.owner).file + a.offset ∧
        w.bytes.length = a.kind.form.width ∧
        memory b ((atId l a.owner).address + a.offset) w.bytes.length = w.bytes.map some := by
  have live := (active_iff trace a).mpr active
  obtain ⟨ordinary,d,win⟩ := has_winner ok.2 live named
  obtain ⟨p,m,id,_,fit⟩ := scope.2.2.2.2.2 a live
  let f := place l (oracle j.source.input) a
  have same : (operand l p.size a).field (targetFor l a.kind d) = f := by
    simp [f,place,operand,Operand.field,named,win]
  have valid : f.fits b.size := ok.2.valid.1.1 _ (ok.2.field live)
  have admits : a.kind.form.admit f.expression := ((Bool.and_eq_true _ _).mp valid).2
  have unique : (spec (candidates j.source.input k)).collision = false := by
    have few := ok.2.resolved.1 k
    simp only [spec,decide_eq_false_iff_not]
    omega
  have w : (spec (candidates j.source.input k)).winner = some d := win
  refine ⟨ordinary,p,m,id,fit,f.write,?_,rfl,Field.length _,?_⟩
  · rw [Operand.relocate,← ordered_eq (i := j.source.input) trace,unique,w]
    change Resolution.resolved ((operand l p.size a).encode (targetFor l a.kind d)) = _
    simp only [Operand.encode,same]
    change Resolution.resolved (if a.kind.form.admit f.expression &&
      decide (a.offset + a.kind.form.width ≤ p.size) then some f.write else none) = _
    simp [admits,fit]
  · rw [Field.length]
    exact (loaded ok scope live).2

end LinkReference
