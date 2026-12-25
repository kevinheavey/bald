import SystemImportFiles
import LinkReferenceSystemEquivalence

/-! The options, the files and all settings of the second link. -/
namespace SystemImport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
computed parsed : ResultOf Command.State := (Command.interpret args : Snapshot _).run files
def jobOf : ResultOf Command.State → Command.Job | .ok s => s.job | .error _ => {inputs := [],output := ""}
computed j1 : Command.Job := jobOf parsed
def st (r : ResultOf (ScriptSource.State × Option String)) : ScriptSource.State := match r with | .ok s => s.1 | .error _ => {}
computed src : ScriptSource.State := st ((j1.read : Snapshot _).run files)
theorem sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
theorem target : go (System.target src) files = .ok .x86 := by rw [go_is]; kernel_rfl
def opt (r : ResultOf SystemLink.Options) : SystemLink.Options := match r with | .ok s => s | .error _ => {output := ""}
computed o1 : SystemLink.Options := opt ((System.settings (System.yielding j1) .x86 none : Snapshot _).run files)
theorem setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by rw [go_is]; kernel_rfl
end SystemImport
