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

theorem live_binding {s : Source} {out : Output} (ok : Correct s out)
    (live : a ∈ sites s (oracle s.input)) (named : a.key = some k) :
    a.kind ≠ .literal ∧ (oracle s.input k = none → a.weakUndef) := by
  have placement := (Bool.and_eq_true _ _).mp ok.placed
  have h := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp placement.2 a live)).2
  rw [named] at h
  obtain ⟨kind,target⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨bne_iff_ne.mp kind,fun missing => by simpa only [missing] using target⟩

/-- The first-strong contract includes duplicate and range diagnostics.
A successful link rules both out at every live symbolic use. -/
theorem relocation (ok : Implements j l b) (scope : Supported j)
    {os : List Object} (trace : Trace j.source.input.regular j.source.input.archive os)
    (active : Active j.source os a) (named : a.key = some k) :
    a.kind ≠ .literal ∧ ∃ p ∈ j.parts, p.block.id = a.owner ∧ a.offset + a.kind.form.width ≤ p.size ∧
      ∃ w, (operand l p.size a).relocate (ordered os k) (targetFor l a.kind) a.weakUndef = .resolved (some w) ∧
        w.offset = (atId l a.owner).file + a.offset ∧
        w.bytes.length = a.kind.form.width ∧
        memory b ((atId l a.owner).address + a.offset) w.bytes.length = w.bytes.map some := by
  have live := (active_iff trace a).mpr active
  obtain ⟨ordinary,weak⟩ := live_binding ok.2 live named
  obtain ⟨p,m,id,_,fit⟩ := scope.2.2.2.2.2 a live
  let f := place l (oracle j.source.input) a
  let n := ((oracle j.source.input k).map (targetFor l a.kind)).getD 0
  have same : (operand l p.size a).field n = f := by
    simp [n,f,place,operand,Operand.field,named]
  have valid : f.fits b.size := ok.2.valid.1.1 _ (ok.2.field live)
  have admits : a.kind.form.admit f.expression := ((Bool.and_eq_true _ _).mp valid).2
  have unique : (spec (candidates j.source.input k)).collision = false := by
    have few := ok.2.resolved.1 k
    simp only [spec,decide_eq_false_iff_not]
    omega
  have stored : (operand l p.size a).encode n = some f.write := by
    simp only [Operand.encode,same]
    change (if a.kind.form.admit f.expression &&
      decide (a.offset + a.kind.form.width ≤ p.size) then some f.write else none) = _
    simp [admits,fit]
  refine ⟨ordinary,p,m,id,fit,f.write,?_,rfl,Field.length _,?_⟩
  · have w : (spec (candidates j.source.input k)).winner = oracle j.source.input k := rfl
    rw [Operand.relocate,← ordered_eq (i := j.source.input) trace,unique,w]
    cases win : oracle j.source.input k with
    | none =>
      simp only [n,win,Option.map_none,Option.getD_none] at stored
      simp [weak win,stored]
    | some d =>
      simp only [n,win,Option.map_some,Option.getD_some] at stored
      simp [stored]
  · rw [Field.length]
    exact (loaded ok scope live).2

end LinkReference
