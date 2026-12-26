import SystemExampleOpen

/-! The fixed-address command, parsed on the same two files as SystemExample. -/
namespace LinkReference.Equivalence.DriverRouteEvidence.Witness
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run
open SystemExample (disk jobOf st opt)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def args : List String := ["-static","-s","-z","noexecstack","-o","out","a.o","b.o"]
computed parsed : ResultOf Command.State := (Command.interpret args : Snapshot _).run disk
computed j1 : Command.Job := jobOf parsed
computed src : ScriptSource.State := st ((j1.read : Snapshot _).run files)
theorem sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
theorem target : go (System.target src) files = .ok .x86 := by rw [go_is]; kernel_rfl
computed o1 : SystemLink.Options := opt ((System.settings (System.yielding j1) .x86 none : Snapshot _).run files)
theorem setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by rw [go_is]; kernel_rfl
abbrev words : List String := args
theorem words_ : (Command.expand .gnu 16 args : Snapshot _).run files = .ok words := by kernel_rfl
theorem plugged : plugins words := by
  have no : words.all (fun w => !(w.startsWith "-plugin-opt" || w.startsWith "--plugin-opt")) = true := by decide_cbv
  intro w hw o
  have := List.all_eq_true.mp no w hw
  rcases o with o | o <;> simp [o] at this
noncomputable def stateOf : Command.State := match parsed with | .ok s => s | .error _ => {job := {inputs := [],output := ""}}
theorem interprets : (Command.interpret args : Snapshot _).run files = .ok stateOf := by kernel_rfl
theorem job_ : stateOf.job = j1 := by kernel_rfl
theorem given : ∀ o ∈ stateOf.job.given, o ∉ unshared := by
  have none_ : stateOf.job.given.all (fun o => !unshared.contains o) = true := by decide +kernel
  intro o mem no
  have := List.all_eq_true.mp none_ o mem
  simp [no] at this
theorem hands : Hands files args j1 := by
  have h : Hands files args stateOf.job := .intro words_ plugged interprets given (by kernel_rfl) (by change stateOf.job.options.flavor ≠ some .lld; rw [show stateOf.job.options.flavor = some .gnu from by kernel_rfl]; decide)
    (.inr (by rw [job_]; kernel_rfl))
  rwa [job_] at h
#print axioms hands
end LinkReference.Equivalence.DriverRouteEvidence.Witness
