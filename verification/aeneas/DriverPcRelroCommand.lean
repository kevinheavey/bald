import DriverPositiveExampleCommand

/-! Keep the argument vector, file snapshot, job and selection together. -/
namespace DriverPcRelro
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open LinkReference.Equivalence.DriverPositiveExample.PC (files program programs setting)
open LinkReference.Equivalence.DriverRouteEvidence.Witness (args stateOf j1 job_ o1)

structure Enabled (p : SystemLink.Meaning.Selection) : Prop where
  kind : p.options.kind = .exec
  page : p.options.pageSize = 4096
  on_ : p.options.relro = true
  later : p.options.now = false
  stack : p.options.execStack = false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem command :
    (Command.interpret args : Snapshot _).run files = .ok stateOf ∧ stateOf.job = j1 ∧
    go (System.settings (System.yielding j1) .x86 none) files = .ok o1 ∧
    go (System.program j1) files = .ok program ∧ program.options = o1 ∧ j1.stacked = true ∧ Enabled program := by
  refine ⟨?_,job_,setting,programs,?_,?_,?_,?_,?_,?_,?_⟩ <;> kernel_rfl

theorem enabled : Enabled program := command.2.2.2.2.2.2

/- These are input atoms. Merging and filtering can change their
number, order and sizes. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem atoms : program.atoms.toList.map (fun a => (a.data.name,a.data.flags,a.data.size)) =
    [(".text",6,8),(".data",3,1),(".bss",3,0),(".text",6,1),(".data",3,1),(".bss",3,0)] := by
  kernel_rfl

#print axioms atoms
#print axioms command
#print axioms enabled
end DriverPcRelro
