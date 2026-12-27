import SystemExampleCommand
import LinkReferenceSystemEquivalence

/-! The files, the machine and all settings of the link. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
def st (r : ResultOf (ScriptSource.State × Option String)) : ScriptSource.State := match r with | .ok s => s.1 | .error _ => {}

/-- Check the whole read once. Computing each field of its result separately
would repeat the input walk for every directory and flag. -/
noncomputable def src : ScriptSource.State :=
  { dirs := j1.searchDirs
    inputs := #[.file "a.o" {static := true}, .file "b.o" {static := true}] }
theorem sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
theorem src_is : st ((j1.read : Snapshot _).run files) = src := by
  rw [← go_is,sources]; rfl

theorem target : go (System.target src) files = .ok .x86 := by rw [go_is]; kernel_rfl
def opt (r : ResultOf SystemLink.Options) : SystemLink.Options := match r with | .ok s => s | .error _ => {output := ""}
/-- The full settings check below validates every default as well as these fields. -/
noncomputable def o1 : SystemLink.Options := {output := "out", kind := .pie, needsEntry := false}
theorem setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by rw [go_is]; kernel_rfl
theorem o1_is : opt ((System.settings (System.yielding j1) .x86 none : Snapshot _).run files) = o1 := by
  rw [← go_is,setting]; rfl

def obj (r : ResultOf SystemLink.ObjectFile) : SystemLink.ObjectFile := match r with | .ok s => {s with bytes := .empty} | .error _ => default
end SystemExample
