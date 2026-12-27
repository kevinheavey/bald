import SystemExampleOpen
import DriverStripParity

/-! The fixed-address command, parsed on the same two files as SystemExample. -/
namespace LinkReference.Equivalence.DriverRouteEvidence.Witness
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run
open SystemExample (disk jobOf st opt)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def args : List String := ["-static","-s","-z","noexecstack","-o","out","a.o","b.o"]

-- Check the stripped command against the full parser state once, before
-- choosing either snapshot. In particular the option history still includes -s.
noncomputable abbrev parsed : ResultOf Command.State :=
  .ok (DriverStripParity.state true ["a.o","b.o"])

private theorem parseArgs : (Command.interpret args : Snapshot _) =
    pure (DriverStripParity.state true ["a.o","b.o"]) := by kernel_rfl

theorem parsed_is : (Command.interpret args : Snapshot _).run disk = parsed := by
  rw [parseArgs]
  rfl

computed j1 : Command.Job := jobOf parsed

-- The fixed executable and SystemExample's static PIE give the same
-- arguments to the script reader. Only the read and target are shared.
private theorem sameRead : (j1.read : Snapshot _) = SystemExample.j1.read := by kernel_rfl

noncomputable abbrev src : ScriptSource.State := SystemExample.src
theorem src_is : st ((j1.read : Snapshot _).run files) = src := by
  rw [sameRead]
  exact SystemExample.src_is
theorem sources : go j1.read files = .ok (src,none) := by
  rw [sameRead]
  exact SystemExample.sources
theorem target : go (System.target src) files = .ok .x86 := SystemExample.target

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
theorem interprets : (Command.interpret args : Snapshot _).run files = .ok stateOf := by
  rw [parseArgs]
  rfl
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
