import BaldStageNames
import LinkSharedAsks
import SharedObjects

/-! Bald's reading of the command `-static -o out a.o b.o` agrees with the one of the reference. -/
namespace SharedCommand
open BaldStage LinkReference LinkShared LinkShared.Run LinkEvaluate CoreLink
set_option maxRecDepth 100000

def files_ : List (Sequence.Tree Given) := [.leaf ⟨"a.o",false,first⟩,.leaf ⟨"b.o",false,second⟩]

theorem named : src.files = [.file "a.o" {static := true},.file "b.o" {static := true}] := by kernel_rfl
theorem same : (SharedObjects.settings.entry,SharedObjects.settings.forced,SharedObjects.settings.defined,SharedObjects.settings.gc,SharedObjects.settings.index,
      SharedObjects.settings.finish) =
    (stateOf.job.options.start.bytes,stateOf.job.options.forced.map LinkObjects.SymbolName.bytes,
      stateOf.job.options.definitions.map (fun a => (a.name.bytes,a.value)),stateOf.job.gc,stateOf.job.frameHeader,stateOf.job.finish) := by kernel_rfl

/-- **Stage 90 for this command.** -/
theorem arguments : Arguments Run.files args SharedObjects.settings files_ := by
  have s := same
  simp only [Prod.mk.injEq] at s
  refine ⟨stateOf,src,none,(go_is _ _).symm.trans interprets,by rw [job_]; exact sources,⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2⟩,?_⟩
  rw [named]
  exact .cons (.file rfl) (.cons (.file rfl) .nil)

#print axioms arguments
end SharedCommand
