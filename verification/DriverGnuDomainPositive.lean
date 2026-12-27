import DriverGnuDomainExamples
import DriverPositiveExample

namespace LinkReference.Equivalence.DriverGnuDomain
open DriverPositiveExample
open DriverRouteEvidence.Witness (args)

theorem positive : Domain PC.files args ∧ AsksSystemFor inv PC.files args PC.program ∧
    referenceFor inv PC.files args = some PC.own ∧ ¬ Excused PC.program :=
  ⟨pc,PC.bfd⟩

/-- Specialize the acceptance and agreement obligations at the raw
driver boundary, without assuming that Bald returns a file. -/
theorem mustLink {bald} (eqv : SystemEquivalentIfFor inv Domain bald) :
    ∃ out, bald PC.files args = some out ∧ Shows PC.program out := by
  obtain ⟨member,ask,ref,no⟩ := positive
  have ok := (eqv.accepts _ _ _ member ask (by rw [ref]; rfl)).resolve_right no
  cases answer : bald PC.files args with
  | none => rw [answer] at ok; cases ok
  | some out => exact ⟨out,rfl,(eqv.agrees _ _ _ _ _ member ask ref answer).2⟩

#print axioms positive
#print axioms mustLink
end LinkReference.Equivalence.DriverGnuDomain
