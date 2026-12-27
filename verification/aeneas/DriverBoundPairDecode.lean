import DriverBoundPairRead

/-! Run the static decoder on the caller (not the old ret-only input)
and its provider. Check the two exact definitions in the same result. -/
namespace LinkReference.Equivalence.DriverBoundPair
open LinkObjects LinkResolve
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev Decoded := Input × List Part × List Absolute

def selected (x : Decoded) := (select x.1).flatMap Object.defs

private def checks (x : Decoded) : Bool :=
  decide ((∀ o ∈ select x.1, o.groups = [] ∧ o.linkonce.entries = []) ∧
    (∀ p ∈ x.2.1, p.block.linkOrder = none) ∧
    selected x = [fromSymbol 0 1 entry,fromSymbol 1 1 provider] ∧
    lookup x.1 (key entry.name) = some (fromSymbol 0 1 entry) ∧
    lookup x.1 (key demand.name) = some (fromSymbol 1 1 provider))

private theorem run : ∃ x, decodeWith reg [] options .reference = .ok x ∧ checks x = true :=
  LinkShared.run_ok (by decide +kernel)

noncomputable def decoded := run.choose

theorem decodes : decodeWith reg [] options .reference = .ok decoded := run.choose_spec.1

theorem facts : DriverPassKeep.Simple decoded.1 ∧
    (∀ p ∈ decoded.2.1, p.block.linkOrder = none) ∧
    selected decoded = [fromSymbol 0 1 entry,fromSymbol 1 1 provider] ∧
    lookup decoded.1 (key entry.name) = some (fromSymbol 0 1 entry) ∧
    lookup decoded.1 (key demand.name) = some (fromSymbol 1 1 provider) :=
  by
    have h : checks decoded = true := run.choose_spec.2
    unfold checks at h
    unfold DriverPassKeep.Simple
    exact of_decide_eq_true h

theorem owners : ∀ p ∈ decoded.2.1, ∀ id, p.block.linkOrder = some id →
    ∃ q ∈ decoded.2.1, q.block.id = id := by
  intro p mem id link
  rw [facts.2.1 p mem] at link
  contradiction

/-- Assigning the provider to the caller changes the file-qualified
section even though both definitions have section index 1. -/
theorem wrongOwner :
    lookup decoded.1 (key demand.name) ≠ some (fromSymbol 0 1 provider) := by
  rw [facts.2.2.2.2]
  decide +kernel

#print axioms decodes
#print axioms facts
#print axioms owners
#print axioms wrongOwner
end LinkReference.Equivalence.DriverBoundPair
