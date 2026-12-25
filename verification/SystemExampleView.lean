import SystemExampleNumber

/-! The file as a loader reads it. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run LinkReference.Equivalence
open SystemLink.Meaning
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
evaluated viewed : ResultOf SystemLink.View := SystemLink.View.read file .x86 image.startup
noncomputable def viewOf : ResultOf SystemLink.View → SystemLink.View | .ok v => v | .error _ => {machine := .x86,kind := 0,start := 0,segments := [],access := [],physical := [],tags := [],interp := none,entries := [],sites := {},versions := [],optional := [],own := []}
evaluated view : SystemLink.View := viewOf viewed
theorem views : SystemLink.View.read file .x86 image.startup = .ok view := by rw [viewed_is,← view_is]; rfl
noncomputable def opened : File := ⟨file,view,(SystemLink.View.read_sound views).1,view.spans file,rfl⟩
theorem opensFile : File.open file image.startup = .ok opened := by
  unfold File.open
  split
  · rename_i v h
    cases views.symm.trans h; rfl
  · rename_i e h; cases views.symm.trans h
end SystemExample
