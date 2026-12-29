import DriverImageSections

/-! Controls at arbitrary native offsets. Neither writable byte may be
silently dropped or substituted by the other object's contribution. -/
namespace DriverImageSections.Controls
open LinkReference.Equivalence.DriverPositiveExample
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {J : Type} {x : Batch J} {s : Sites J} {b : ByteArray}

theorem dataBytes (run : Published x b) (jobs : Copies x s) :
    b.data[x.start s.firstData]? = some 5 ∧ b.data[x.start s.secondData]? = some 6 ∧
    b.data[x.start s.provider]? = some 195 := by
  have a := read run jobs.firstData 0 (by decide +kernel)
  have d := read run jobs.secondData 0 (by decide +kernel)
  have t := read run jobs.provider 0 (by decide +kernel)
  exact ⟨a,d,t⟩

theorem exchanged (run : Published x b) (jobs : Copies x s) :
    ¬ Published x (LinkRoutes.store b (x.start s.secondData,5)) := by
  intro bad
  have bound := (Array.getElem?_eq_some_iff.mp (dataBytes run jobs).2.1).1
  have changed : (LinkRoutes.store b (x.start s.secondData,5)).data[x.start s.secondData]? =
      some 5 := Array.getElem?_setIfInBounds_self_of_lt bound
  exact absurd (changed.symm.trans (dataBytes bad jobs).2.1) (by decide)

theorem distinct (run : Published x b) (jobs : Copies x s) :
    x.start s.firstData ≠ x.start s.secondData := by
  intro eq
  obtain ⟨a,d,_⟩ := dataBytes run jobs
  rw [eq] at a
  exact absurd (a.symm.trans d) (by decide)

/-- Negative displacement and both nonzero gaps of the caller. -/
theorem backward :
    CoreLink.Patch.put (PC.first.extract 64 72) 3 (encoded (-8)) =
      .ok ⟨#[72,141,5,248,255,255,255,195]⟩ := by kernel_rfl

#print axioms dataBytes
#print axioms exchanged
#print axioms distinct
#print axioms backward
end DriverImageSections.Controls
