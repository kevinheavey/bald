import DriverUnifiedScopeMeaning
import DriverPairClashDomain

/-! Discharge the archive condition on the two reads, then use the
existing reference classification on every raw snapshot in Scope. -/
namespace LinkReference.Equivalence.DriverArchiveVoid
open CoreLink DriverGnuDomain DriverUnifiedScope
open DriverRouteEvidence.Witness (args)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem objectCase : MissingPair.Direct.ObjectCase := by
  intro u _
  exact object u

/-- Both the decoded input list and the files selected by the direct
calls model give the same answer to the reference archive test. -/
theorem selection :
    MissingPair.NoMembers ∧
    System.beyond MissingPair.inputs MissingPair.program = none ∧
    AsksSystemFor inv MissingPair.files args MissingPair.program ∧
    ClashesFor inv MissingPair.files args :=
  ⟨MissingPair.Direct.noMembers.mp objectCase,MissingPair.within MissingPair.noMembers,
    MissingPair.asks MissingPair.noMembers,MissingPair.clash MissingPair.noMembers⟩

theorem separation {fs xs} (h : Scope fs xs) :
    MeantFor inv fs xs ∧
    (classify fs = .caller ↔ ¬ ClashesFor inv fs xs) ∧
    (classify fs = .repeated ↔ ¬ ∃ p, AsksSystemFor inv fs xs p) ∧
    (classify fs = .renamed ↔ DriverAuditRefusal.Missing inv fs xs) :=
  DriverUnifiedScope.separation MissingPair.noMembers h

/-- Every class has a raw witness inside the claim. -/
theorem witnesses (k : InputKind) :
    ∃ fs, Scope fs args ∧ classify fs = k ∧ MeantFor inv fs args :=
  ⟨snapshot k,DriverUnifiedScope.inhabited k,recognized k,
    (separation (DriverUnifiedScope.inhabited k)).1⟩

#print axioms objectCase
#print axioms selection
#print axioms separation
#print axioms witnesses
end LinkReference.Equivalence.DriverArchiveVoid
