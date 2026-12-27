import DriverDataWrittenReference
import DriverDataWrittenRead

/-! A concrete GNU static driver obligation. The byte equalities concern the
Lean reference. An implementation satisfying the claim may choose other places. -/
namespace LinkReference.Equivalence.DriverGnuDomain.DataWritten
open LinkReference SystemLink.Meaning DataSplit
open DriverRouteEvidence.Witness (args o1)

theorem means : Means program own :=
  ⟨[],places,opened,rfl,by rw [startup_same]; exact opens_own,by rw [case_is]; exact all_right⟩

/-- The same bytes pass through the writer, finish, and loader. -/
theorem witness : Domain files args ∧ AsksSystemFor inv files args program ∧
    ¬ Excused program ∧ CrossFile program ∧
    SystemLink.prepare o1 inputs = .ok image ∧ Placed image ∧
    image.write = .ok own ∧ referenceFor inv files args = some own ∧
    File.open own image.startup = .ok opened ∧ ReadBack own case ∧ Means program own := by
  obtain ⟨d,a,u,c,p,l⟩ := DataSplit.witness
  exact ⟨d,a,u,c,p,l,writes,refers,opens_own,readBack,means⟩

/-- A consequence for any candidate satisfying the ordinary driver claim.
No equivalence assumption is used to produce the reference witness above. -/
theorem mustLink {bald} (eqv : SystemEquivalentIfFor inv Domain bald) :
    ∃ out, bald files args = some out ∧ Shows program out := by
  have ok := (eqv.accepts _ _ _ member asks (by rw [refers]; rfl)).resolve_right unexcused
  cases answer : bald files args with
  | none => rw [answer] at ok; cases ok
  | some out => exact ⟨out,rfl,(eqv.agrees _ _ _ _ _ member asks refers answer).2⟩

#print axioms witness
#print axioms mustLink
end LinkReference.Equivalence.DriverGnuDomain.DataWritten
