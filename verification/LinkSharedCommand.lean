import LinkSharedFiles

/-! The options and inputs that the reference reads from the command. -/
namespace LinkShared.Run
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def disk : Files where
  read p := if p = "a.o" then some one else if p = "b.o" then some two else none
theorem disk_is : disk = files := by unfold disk files; rw [one_is,two_is]
computed parsed : ResultOf Command.State := (Command.interpret args : Snapshot _).run disk
noncomputable def stateOf : Command.State := match parsed with | .ok s => s | .error _ => {job := {inputs := [],output := ""}}
def jobOf : ResultOf Command.State → Command.Job | .ok s => s.job | .error _ => {inputs := [],output := ""}
computed j1 : Command.Job := jobOf parsed
computed kept : ResultOf Command.Job := (j1.retained : Snapshot _).run disk
computed refused : ResultOf Unit := j1.refuse Command.loaderSettings
theorem kept_ : kept = .ok j1 := rfl

end LinkShared.Run
