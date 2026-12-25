import SystemExampleReadSecond

/-! The inputs, after the options that change objects. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
noncomputable def inputs : List SystemLink.Input := [.object a,.object b]
theorem edit_a : SystemLink.Finish.edit j1.finish o1 "a.o" false first = .ok a := by
  unfold SystemLink.Finish.edit
  rw [show j1.finish.wrap.isEmpty = true from by kernel_rfl,show j1.finish.exports = none from by kernel_rfl]
  simp only [ite_true,Option.isNone_none]
  change (_ <$> _ <$> _ <$> _ <$> SystemLink.ObjectFile.read "a.o" first) = _
  rw [read_a]; kernel_rfl
theorem edit_b : SystemLink.Finish.edit j1.finish o1 "b.o" false second = .ok b := by
  unfold SystemLink.Finish.edit
  rw [show j1.finish.wrap.isEmpty = true from by kernel_rfl,show j1.finish.exports = none from by kernel_rfl]
  simp only [ite_true,Option.isNone_none]
  change (_ <$> _ <$> _ <$> _ <$> SystemLink.ObjectFile.read "b.o" second) = _
  rw [read_b]; kernel_rfl
end SystemExample
