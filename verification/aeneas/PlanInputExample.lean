import PlanFitsExample
import PlanPatch

/-! **What `PlanInput` assumes of a section can hold**, for the section of `PlanFitsExample` and the step that the planner takes for it. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch
open PlanFitsExample
namespace PlanInputExample

/-- The step: the last byte is copied. -/
def step : PlanLoop.Step :=
  { i := 0#usize, id := (3#u32 : Std.U32), sec := sec, windows := windows, check := .Output, field := 0#usize, planned := .Kept,
    made := [⟨some ⟨some 4#u64,4#u64,2#usize,.Gaps (vec [⟨3#usize,4#usize,3#usize⟩]) 0#u64⟩,none,none⟩] }

private theorem recorded {o : Previous} (h : PlanStep.Recorded (σ := Unit) pb 0#usize .Output o) : o = old := by
  obtain ⟨check,flags,size,hash,windows⟩ := o
  obtain ⟨c,f,s,a,w⟩ := h
  dsimp only at c f s a w
  subst c
  obtain rfl : 3#u8 = flags := ok_injective f
  obtain rfl : 4#u32 = size := by simpa [pb,vec] using s
  obtain rfl : 6#u64 = hash := ok_injective a
  obtain rfl : 1#u64 = windows := ok_injective w
  rfl

private theorem job : PlanStep.job (σ := Unit) pb (3#u32 : Std.U32) = ok (some (4#u64,4#u64)) := by
  simp [PlanStep.job,pb,std.collections.hash.map.HashMap.get,std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,
    bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId.eq]

theorem known : PlanInput.Section (σ := Unit) pb data output step (some (p,q)) [(1,2),(2,3)] where
  order := by refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [step,sec,WindowGaps.Ordered]
  recalls := by rintro x ⟨⟩ o was; rw [recorded was]; exact recalls
  placed := fun _ h => by cases h
  unplaced := fun h => by have := ok_injective (job.symm.trans h); cases this
  table := fun k h => by cases h
  empty := fun o was h => by rw [recorded was] at h; exact absurd h (by simp [PlanVerdict.Flag,old])
  ignored := fun h => by cases h
  aggregate := fun h => by cases h
  inside := by
    rintro x ⟨⟩ k some_
    have : k = 1 := by by_contra no; simp [p,no] at some_
    subst this; decide
  resized := by
    rintro x ⟨⟩ part m o new slot moves snap copy out mode
    obtain rfl := List.mem_singleton.mp m
    cases out; cases mode

#print axioms known

end PlanInputExample
