import DriverPositiveExampleCommand

/-! The two-file PC32 command with -z norelro. This checks the
reference settings only. Reusing the object rows does not assert any
reference link result for the changed command. -/
namespace DriverAddressPass.Sample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open LinkReference.Equivalence.DriverPositiveExample.PC (files program)
open SystemExample (opt jobOf)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def args : List String := ["-static","-s","-z","noexecstack","-z","norelro","-o","out","a.o","b.o"]
computed parsed : ResultOf Command.State := (Command.interpret args : Snapshot _).run files
computed job : Command.Job := jobOf parsed
computed opts : SystemLink.Options := opt ((System.settings (System.yielding job) .x86 none : Snapshot _).run files)

theorem reads : (∃ state, (Command.interpret args : Snapshot _).run files = .ok state ∧ state.job = job) ∧
    go (System.settings (System.yielding job) .x86 none) files = .ok opts := by
  constructor
  · refine ⟨match parsed with | .ok s => s | .error _ => {job := {inputs := [],output := ""}},?_,?_⟩ <;> kernel_rfl
  · rw [go_is]; kernel_rfl

noncomputable def selected : SystemLink.Meaning.Selection := { program with options := opts }

theorem settings : selected.options.kind = .exec ∧ selected.options.pageSize = 4096 ∧
    selected.options.relro = false ∧ selected.options.execStack = false := by
  refine ⟨?_,?_,?_,?_⟩ <;> kernel_rfl

#print axioms reads
#print axioms settings
end DriverAddressPass.Sample
