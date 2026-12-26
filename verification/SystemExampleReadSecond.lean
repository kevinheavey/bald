import SystemExampleRead

/-! What the detailed linker reads in the second object. It is a module of its own to save memory. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

abbrev b0 : SystemLink.ObjectFile :=
  ⟨"b.o",.x86,0,readerSections 6 0 48 36,
    #[⟨"",0,0,0,.undefined,0,0,0⟩,⟨"f",1,0,0,.inside 1,0,0,0⟩],
    [],[],0,[],false,.empty,#[],false⟩

private theorem plain_b : plain "b.o" second = .ok {b0 with bytes := second} := by kernel_rfl
theorem b0_is : obj (plain "b.o" second) = b0 := congrArg obj plain_b
noncomputable def b : SystemLink.ObjectFile := {b0 with bytes := two}
theorem read_b : SystemLink.ObjectFile.read "b.o" second = .ok b :=
  (plain_is "b.o" second).trans (by unfold b; rw [two_is]; exact plain_b)
end SystemExample
