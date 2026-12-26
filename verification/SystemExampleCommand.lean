import LinkSharedFiles

/-! The options that the Lean linker reads from the command `ld -static -pie --no-dynamic-linker -s -z noexecstack -o out a.o b.o`. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared.Run
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
def args : List String := ["-static","-pie","--no-dynamic-linker","-s","-z","noexecstack","-o","out","a.o","b.o"]
def disk : Files where
  read p := if p = "a.o" then some one else if p = "b.o" then some two else none
computed parsed : ResultOf Command.State := (Command.interpret args : Snapshot _).run disk
def jobOf : ResultOf Command.State → Command.Job | .ok s => s.job | .error _ => {inputs := [],output := ""}
computed j1 : Command.Job := jobOf parsed
end SystemExample
