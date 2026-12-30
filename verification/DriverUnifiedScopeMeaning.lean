import DriverUnifiedScope
import DriverGnuDomainPositive
import DriverTwicePair
import DriverMissingPairDiagnostic

/-! Separation at the claim boundary. This concerns the Lean selection
and reference. Nothing here identifies production Rust with either model. -/
namespace LinkReference.Equivalence.DriverUnifiedScope
open CoreLink LinkEvaluate DriverGnuDomain DriverPositiveExample
open DriverRouteEvidence.Witness (args j1 o1 src)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

variable {fs : Files} {xs : List String}

/-- The actual opened options are the same even when selection fails. -/
theorem opened (h : Scope fs xs) :
    HandsFor inv fs xs j1 ∧ ∃ a : SystemLink.ObjectFile,
      (System.opened j1 : Snapshot _).run fs =
        .ok (src,o1,[SystemLink.Input.object a,.object SystemExample.b]) := by
  rcases (casesOf _ _).mp h with ⟨rfl,rfl | rfl | rfl⟩
  · refine ⟨?_,PC.a,(go_is _ _).symm.trans PC.opens⟩
    rw [← DriverRouteEvidence.Witness.job_]
    exact .intro (words := args) (by rw [expansion pc]; rfl)
      DriverRouteEvidence.Witness.plugged (s := DriverRouteEvidence.Witness.stateOf)
      (by rw [interpret pc]; kernel_rfl) DriverRouteEvidence.Witness.given
      (by kernel_rfl) ((gnuMatches pc _).mpr (by kernel_rfl))
      (.inr (by rw [DriverRouteEvidence.Witness.job_]; exact (go_is _ _).symm.trans PC.takes))
  · exact ⟨Clash.hands,Clash.a,(go_is _ _).symm.trans Clash.opened⟩
  · exact ⟨MissingPair.hands,MissingPair.a,(go_is _ _).symm.trans MissingPair.opens⟩

evaluated missingOnce : Bool := SystemLink.single o1 (SystemLink.supplied o1 MissingPair.inputs)

/-- The strict choice of files succeeds for the missing pair. -/
theorem onlyOnce : ∃ c, (SystemLink.request o1).choose (SystemLink.supplied o1 MissingPair.inputs) = .ok c := by
  have once : SystemLink.single o1 (SystemLink.supplied o1 MissingPair.inputs) = true := by rw [missingOnce_is]; rfl
  unfold SystemLink.single at once
  cases ran : (SystemLink.request o1).choose (SystemLink.supplied o1 MissingPair.inputs) with
  | ok c => exact ⟨c,rfl⟩
  | error => rw [ran] at once; cases once

/-- The missing pair cannot obtain MeantFor through either duplicate
constructor. Strict choice has already succeeded before the live use. -/
theorem onlyMissing : ClashesFor inv MissingPair.files args ↔
    DriverAuditRefusal.Missing inv MissingPair.files args := by
  obtain ⟨_,chosen⟩ := onlyOnce
  exact DriverAuditRefusal.strict_iff_missing MissingPair.hands
    ((go_is _ _).symm.trans MissingPair.opens)
    (by rw [DriverRouteEvidence.Witness.agreed_is]; rfl)
    DriverTwicePair.ordinary.2.2.2.1 DriverTwicePair.ordinary.2.2.2.2 chosen

/-- Locate the exact remaining exclusion check. Even a different
witness for MeantFor has to pass it on these same decoded inputs. -/
theorem missingBoundary : MeantFor inv MissingPair.files args ↔
    System.beyond MissingPair.inputs MissingPair.program = none := by
  have op := (go_is _ _).symm.trans MissingPair.opens
  have prog := (go_is _ _).symm.trans MissingPair.programs
  constructor
  · intro meant
    have asked : ∃ p, AsksSystemFor inv MissingPair.files args p := by
      rcases meant with ask | clash
      · exact ask
      · obtain ⟨p,h,_⟩ := onlyMissing.mp clash
        exact ⟨p,h⟩
    obtain ⟨_,hands,other,made,_,within⟩ := asked
    cases DriverAuditRefusal.sameJob MissingPair.hands hands
    cases op.symm.trans other
    cases prog.symm.trans made
    exact within
  · intro within
    exact .inl ⟨_,.intro MissingPair.hands op prog MissingPair.covers within⟩

theorem meant_iff (h : Scope fs xs) :
    MeantFor inv fs xs ↔ (classify fs = .renamed →
      System.beyond MissingPair.inputs MissingPair.program = none) := by
  rcases (casesOf _ _).mp h with ⟨rfl,rfl | rfl | rfl⟩
  · rw [show classify PC.files = .caller from recognized .caller]
    exact iff_of_true (.inl ⟨_,PC.bfd.1⟩) (by intro eq; cases eq)
  · rw [show classify Clash.files = .repeated from recognized .repeated]
    exact iff_of_true (.inr Clash.clashes) (by intro eq; cases eq)
  · rw [show classify MissingPair.files = .renamed from recognized .renamed]
    exact ⟨fun m _ => missingBoundary.mp m,fun h => missingBoundary.mpr (h rfl)⟩

/-- Observe strict selection and the symbol at the PC32 site before
any scan or emission. The two callers use symbol 2 in file 0. -/
theorem selectionCases (h : Scope fs xs) :
    ((System.program j1 : Snapshot _).run fs).map
      (fun p => p.plan.lacks (p.link.key 0 2)) =
      match classify fs with
      | .caller => .ok false
      | .repeated => .error DriverDuplicateRegular.diagnostic
      | .renamed => .ok true := by
  rcases (casesOf _ _).mp h with ⟨rfl,rfl | rfl | rfl⟩
  · rw [show classify PC.files = .caller from recognized .caller,
      ← go_is,PC.programs]
    have supplied := MissingPair.repaired.2
    rw [MissingPair.site.1] at supplied
    exact congrArg Except.ok supplied
  · rw [show classify Clash.files = .repeated from recognized .repeated,
      DriverTwicePair.program_error]
    rfl
  · rw [show classify MissingPair.files = .renamed from recognized .renamed,
      ← go_is,MissingPair.programs]
    have absent := MissingPair.lacks
    rw [MissingPair.site.1] at absent
    exact congrArg Except.ok absent

/-- Unconditional reference behavior, including the rooted undefined
use. The opaque archive walk is irrelevant to this result. -/
theorem referenceCases (h : Scope fs xs) :
    referenceFor inv fs xs = (match classify fs with
      | .caller => some PC.own
      | .repeated | .renamed => none) := by
  rcases (casesOf _ _).mp h with ⟨rfl,rfl | rfl | rfl⟩
  · rw [show classify PC.files = .caller from recognized .caller]
    exact PC.bfd.2.1
  · rw [show classify Clash.files = .repeated from recognized .repeated]
    exact DriverTwicePair.witness.2.2.1
  · rw [show classify MissingPair.files = .renamed from recognized .renamed]
    exact MissingPair.refused

/-- NoMembers is the existing archive-walk equation for two literal
object inputs. It is neither part of Scope nor an implementation premise. -/
theorem separation (direct : MissingPair.NoMembers) (h : Scope fs xs) :
    MeantFor inv fs xs ∧
    (classify fs = .caller ↔ ¬ ClashesFor inv fs xs) ∧
    (classify fs = .repeated ↔ ¬ ∃ p, AsksSystemFor inv fs xs p) ∧
    (classify fs = .renamed ↔ DriverAuditRefusal.Missing inv fs xs) := by
  rcases (casesOf _ _).mp h with ⟨rfl,rfl | rfl | rfl⟩
  · have ask : ∃ p, AsksSystemFor inv PC.files args p := ⟨_,PC.bfd.1⟩
    have clean : ¬ ClashesFor inv PC.files args := by
      intro clash
      cases PC.bfd.2.1.symm.trans (reference_clashes_for clash)
    have supplied : ¬ DriverAuditRefusal.Missing inv PC.files args := by
      rintro ⟨_,asked,_,mem,_,listed,real,lacks⟩
      exact clean (.missing asked mem listed real lacks)
    rw [show classify PC.files = .caller from recognized .caller]
    exact ⟨.inl ask,iff_of_true rfl clean,iff_of_false (by decide) (not_not_intro ask),
      iff_of_false (by decide) supplied⟩
  · obtain ⟨_,clash,_,no⟩ := DriverTwicePair.witness
    rw [show classify Clash.files = .repeated from recognized .repeated]
    exact ⟨.inr clash,iff_of_false (by decide) (not_not_intro clash),iff_of_true rfl no,
      iff_of_false (by decide) (fun ⟨p,ask,_⟩ => no ⟨p,ask⟩)⟩
  · have clash := MissingPair.clash direct
    rw [show classify MissingPair.files = .renamed from recognized .renamed]
    exact ⟨.inr clash,iff_of_false (by decide) (not_not_intro clash),
      iff_of_false (by decide) (fun no => no ⟨_,MissingPair.asks direct⟩),
      iff_of_true rfl (onlyMissing.mp clash)⟩

#print axioms opened
#print axioms missingBoundary
#print axioms selectionCases
#print axioms referenceCases
#print axioms separation
end LinkReference.Equivalence.DriverUnifiedScope
