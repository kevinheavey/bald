import SystemExampleRead

/-! What the detailed linker reads in the second object. It is a module of its own to save memory. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
computed b0 : SystemLink.ObjectFile := obj (plain "b.o" second)
noncomputable def b : SystemLink.ObjectFile := {b0 with bytes := two}
theorem read_b : SystemLink.ObjectFile.read "b.o" second = .ok b := (plain_is "b.o" second).trans (by unfold b; rw [two_is]; kernel_rfl)
end SystemExample
