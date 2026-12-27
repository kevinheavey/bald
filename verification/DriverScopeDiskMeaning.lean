import DriverScopeDisk
import DriverUnifiedScopeMeaning

/-! Transport the Lean reference and the system claim across disks.
The reference result does not require the archive exclusion check. -/
namespace LinkReference.Equivalence.DriverScopeDisk
open CoreLink LinkEvaluate DriverGnuDomain DriverPositiveExample
open DriverUnifiedScope (InputKind classify snapshot recognized inhabited onlyMissing missingBoundary)
open DriverRouteEvidence.Witness (args j1 src o1 stateOf job_)
open DriverAuditRefusal (Missing sameJob)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

variable {d e : Files} {k : InputKind} {xs : List String}

theorem Reads.program (h : Reads d k) (g : Reads e k) :
    (System.program j1 : Snapshot _).run d = (System.program j1 : Snapshot _).run e := by
  rw [← go_is,← go_is (System.program j1) e]
  unfold System.program
  simp only [go_bind,h.opened,g.opened,ok_bind,go_lift]

/-- Even the failure result is preserved. Once the job has taken the
system route, the remainder of planning and building uses pure stages. -/
theorem Reads.link (h : Reads d k) (g : Reads e k) :
    (inv.link args : Snapshot _).run d = (inv.link args : Snapshot _).run e := by
  have plans : go (System.plan j1) d = go (System.plan j1) e := by
    unfold System.plan
    simp only [go_bind,go_lift,h.opened,g.opened]
  have prepares : go j1.prepare d = go j1.prepare e := by
    unfold Command.Job.prepare Command.Job.prepare.system
    rw [show j1.kind = .executable from by kernel_rfl]
    simp only [go_bind,h.front.takes,g.front.takes,ok_bind,ite_true,plans,go_pure]
  have parse (fs : Files) : go (inv.interpret args) fs = .ok stateOf :=
    (go_is _ _).trans (parsed fs)
  have kept (fs : Files) : go stateOf.job.retained fs = .ok j1 := by
    rw [job_,go_is]; rfl
  rw [← go_is,← go_is (inv.link args) e]
  unfold Invocation.link
  simp only [go_bind,parse,ok_bind,kept,prepares,go_lift,go_pure]

theorem referenceCases (h : Scope d xs) :
    referenceFor inv d xs = (match classify d with
      | .caller => some PC.own
      | .repeated | .renamed => none) := by
  obtain ⟨rfl,k,r⟩ := h
  have old := DriverUnifiedScope.referenceCases (inhabited k)
  rw [recognized] at old
  rw [r.kind]
  refine Eq.trans (b := referenceFor inv (snapshot k) args) ?_ (by cases k <;> exact old)
  exact congrArg Except.toOption (r.link (original k))

theorem selectionCases (h : Scope d xs) :
    ((System.program j1 : Snapshot _).run d).map
      (fun p => p.plan.lacks (p.link.key 0 2)) =
      match classify d with
      | .caller => .ok false
      | .repeated => .error DriverDuplicateRegular.diagnostic
      | .renamed => .ok true := by
  obtain ⟨_,k,r⟩ := h
  rw [r.program (original k),DriverUnifiedScope.selectionCases (inhabited k),recognized,r.kind]
  cases k <;> rfl

private theorem Reads.moveOpen (h : Reads d k) (g : Reads e k) :
    (System.opened j1 : Snapshot _).run e = (System.opened j1 : Snapshot _).run d := by
  rw [← go_is,← go_is (System.opened j1) d,g.opened,h.opened]

theorem Reads.asks (h : Reads d k) (g : Reads e k) {p} :
    AsksSystemFor inv d args p → AsksSystemFor inv e args p := by
  rintro ⟨hands,op,prog,covers,within⟩
  cases sameJob h.hands hands
  exact .intro g.hands ((h.moveOpen g).trans op) ((g.program h).trans prog) covers within

theorem Reads.clashes (h : Reads d k) (g : Reads e k) :
    ClashesFor inv d args → ClashesFor inv e args := by
  intro clash
  cases clash with
  | twice hands op covers eager strict chosen twice =>
    cases sameJob h.hands hands
    exact .twice g.hands ((h.moveOpen g).trans op) covers eager strict chosen twice
  | lazyTwice hands op covers lazy strict twice =>
    cases sameJob h.hands hands
    exact .lazyTwice g.hands ((h.moveOpen g).trans op) covers lazy strict twice
  | missing ask atom reloc real lacks =>
    exact .missing (h.asks g ask) atom reloc real lacks

/-- Bidirectional, including negative answers and every candidate program. -/
theorem claim (h : Scope d xs) :
    (∀ p, AsksSystemFor inv d xs p ↔ AsksSystemFor inv (snapshot (classify d)) args p) ∧
    (ClashesFor inv d xs ↔ ClashesFor inv (snapshot (classify d)) args) := by
  obtain ⟨rfl,k,r⟩ := h
  rw [r.kind]
  have g := original k
  exact ⟨fun _ => ⟨r.asks g,g.asks r⟩,r.clashes g,g.clashes r⟩

theorem meant_iff (h : Scope d xs) :
    MeantFor inv d xs ↔ (classify d = .renamed →
      System.beyond MissingPair.inputs MissingPair.program = none) := by
  have old := DriverUnifiedScope.meant_iff (inhabited (classify d))
  rw [recognized] at old
  rw [← old]
  simp only [MeantFor,(claim h).1,(claim h).2]

/-- The two unconditional cases and the exact remaining boundary for
the renamed caller. No archive hypothesis is needed for transport. -/
theorem casesOf (h : Scope d xs) :
    match classify d with
    | .caller => AsksSystemFor inv d xs PC.program ∧ ¬ ClashesFor inv d xs
    | .repeated => ClashesFor inv d xs ∧ ¬ ∃ p, AsksSystemFor inv d xs p
    | .renamed => (ClashesFor inv d xs ↔ Missing inv d xs) ∧
        (AsksSystemFor inv d xs MissingPair.program ↔
          System.beyond MissingPair.inputs MissingPair.program = none) := by
  obtain ⟨ask,clash⟩ := claim h
  simp only [Missing,ask,clash]
  cases classify d
  · exact ⟨PC.bfd.1,fun c => by cases PC.bfd.2.1.symm.trans (reference_clashes_for c)⟩
  · exact ⟨Clash.clashes,DriverTwicePair.witness.2.2.2⟩
  · exact ⟨onlyMissing,fun a => missingBoundary.mp (.inl ⟨_,a⟩),fun within =>
      .intro MissingPair.hands ((go_is _ _).symm.trans MissingPair.opens)
        ((go_is _ _).symm.trans MissingPair.programs) MissingPair.covers within⟩

theorem separation (direct : MissingPair.NoMembers) (h : Scope d xs) :
    MeantFor inv d xs ∧
    (classify d = .caller ↔ ¬ ClashesFor inv d xs) ∧
    (classify d = .repeated ↔ ¬ ∃ p, AsksSystemFor inv d xs p) ∧
    (classify d = .renamed ↔ Missing inv d xs) := by
  have old := DriverUnifiedScope.separation direct (inhabited (classify d))
  rw [recognized] at old
  simp only [MeantFor,Missing,(claim h).1,(claim h).2]
  exact old

#print axioms Reads.link
#print axioms referenceCases
#print axioms selectionCases
#print axioms claim
#print axioms meant_iff
#print axioms casesOf
#print axioms separation
end LinkReference.Equivalence.DriverScopeDisk
