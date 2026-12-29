import DriverArchiveVoidScope
import DriverPairClashDomainRoute

/-! The direct calls model has a failing trace. Applying its domain-wide
driver contract to an implementation still requires a refinement proof. -/
namespace LinkReference.Equivalence.DriverArchiveVoid
open DriverGnuDomain DriverGnuDomain.MissingPair
open DriverRouteEvidence.Witness (args)
open DriverWitness (mix)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The modeled trace really runs on this in-claim invocation, stopping
at the undefined check. The reference independently rejects the link. -/
theorem refusal :
    MeantFor inv files args ∧ referenceFor inv files args = none ∧
    LinkSchedule.Returns LinkRoutes.table .link false Direct.trace ∧
    ∃ s, LinkRoutes.Does Direct.calls mix files args (LinkRoutes.start Direct.calls)
      Direct.trace s ∧ s.checked = none := by
  obtain ⟨s,run,_,_,_,stop⟩ := Direct.executes
  exact ⟨.inr selection.2.2.2,refused,Direct.returns,s,run,stop⟩

theorem routed {bald} (runs : DrivesFor Direct.calls inv mix Domain bald) :
    bald files args = none :=
  Direct.routedDriver objectCase runs

#print axioms refusal
#print axioms routed
end LinkReference.Equivalence.DriverArchiveVoid
