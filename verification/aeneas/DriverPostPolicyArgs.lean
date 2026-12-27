import DriverRouteEvidenceArgs

/-! Read the policy selectors from the command of the driver witness.
The job kind alone does not distinguish a partial link. -/
namespace LinkReference.Equivalence.DriverPostPolicy
open DriverRouteEvidence.Witness (stateOf j1 src)
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem command :
    (Command.interpret DriverRouteEvidence.Witness.args : Snapshot _).run files = .ok stateOf ∧
    stateOf.job = j1 ∧ go j1.read files = .ok (src,none) ∧
    j1.options.flavor = some .gnu ∧ j1.kind = .executable ∧
    j1.finish.relocatable = false ∧ j1.finish.exports = none ∧ j1.dependencies = none := by
  refine ⟨DriverRouteEvidence.Witness.interprets, DriverRouteEvidence.Witness.job_,
    DriverRouteEvidence.Witness.sources, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

#print axioms command
end LinkReference.Equivalence.DriverPostPolicy
