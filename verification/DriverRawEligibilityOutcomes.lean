import DriverRawEligibilityCases
import DriverUnifiedScopeMeaning

/-! Transport the three existing reference observations using the actual
input batch. Snapshot.steady only transports successes, so stop using it
before selection. Equal opened inputs then preserve errors as well. -/
namespace LinkReference.Equivalence.DriverRawEligibility
open CoreLink (Files Snapshot)
open DriverGnuDomain DriverUnifiedScope DriverPositiveExample DriverDomainOpen
open DriverRouteEvidence.Witness (args j1 src o1)
open LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

variable {k : InputKind} {disk : Files}

private theorem self (k : InputKind) : Agrees (snapshot k) (snapshot k) pairPaths := by
  intro p hp
  exact ⟨(directOfDomain (witnesses k).2.1.domain p hp).2.2.1,rfl⟩

private structure Front (d : Files) : Prop where
  takes : go (System.takes j1) d = .ok true
  read : go j1.read d = .ok (src,none)
  target : go (System.target src) d = .ok .x86
  settings : go (System.settings (System.yielding j1) .x86 none) d = .ok o1

private theorem front (same : Agrees (snapshot k) disk pairPaths) : Front disk := by
  let record := fun name => {snapshot k with
    canonical := name
    known := fun p => p == "a.o" || p == "b.o"}
  have within : (record disk.canonical).Within disk := by
    intro p hp
    change (p == "a.o" || p == "b.o") = true at hp
    simp only [Bool.or_eq_true,beq_iff_eq] at hp
    obtain ⟨known,read⟩ := same p (by simpa [pairPaths] using hp)
    exact ⟨known,read,rfl⟩
  have transfer {α} {x : Snapshot α} {v}
      (ok : (fun name => x.run (record name)) = fun _ => .ok v) : go x disk = .ok v :=
    (go_is _ _).trans (x.steady within (congrFun ok disk.canonical))
  constructor <;> apply transfer <;> unfold record <;> cases k <;> kernel_rfl

private theorem batch (same : Agrees (snapshot k) disk pairPaths) :
    go (System.gathered j1 src o1) disk =
      go (System.gathered j1 src o1) (snapshot k) := by
  let xs := DriverDirectLibPair.entries pairPaths
  have named : src.files = arguments xs := by unfold xs; kernel_rfl
  have onDisk : ∀ p ∈ xs.map Prod.fst, Direct disk p :=
    directOfDomain (pairOn same).1.domain
  have fixed : ∀ p ∈ xs.map Prod.fst, Direct (snapshot k) p :=
    directOfDomain (witnesses k).2.1.domain
  have gnu : o1.lazy = false := by kernel_rfl
  have no : j1.loading.asks.isEmpty = true := by kernel_rfl
  rw [go_is,go_is,gathered _ _ _ gnu no named onDisk,gathered _ _ _ gnu no named fixed]
  have a := (same "a.o" (by simp [pairPaths])).2
  have b := (same "b.o" (by simp [pairPaths])).2
  change (List.mapM (edit disk _) ["a.o","b.o"]).map _ =
    (List.mapM (edit (snapshot k) _) ["a.o","b.o"]).map _
  simp only [List.mapM_cons,List.mapM_nil,edit,a,b]

theorem openedOn (same : Agrees (snapshot k) disk pairPaths) :
    go (System.opened j1) disk = go (System.opened j1) (snapshot k) := by
  have x := front same
  have y := front (self k)
  unfold System.opened
  simp only [go_bind,x.read,y.read,ok_bind,x.target,y.target,x.settings,y.settings,
    batch same]
  cases go (System.gathered j1 src o1) (snapshot k) with
  | error => rfl
  | ok inputs =>
    have back (d : Files) : go (System.behind j1 src o1 inputs) d = .ok [] := by
      rw [go_is]; rfl
    cases e : inputs.isEmpty
    · simp only [ok_bind,e,Bool.false_eq_true,ite_false,go_bind,back,go_lift,go_pure]
    · simp only [ok_bind,e,ite_true,go_is]; rfl

private theorem linksOn (same : Agrees (snapshot k) disk pairPaths) :
    referenceFor inv disk args = referenceFor inv (snapshot k) args := by
  have plans : go (System.plan j1) disk = go (System.plan j1) (snapshot k) := by
    unfold System.plan
    simp only [go_bind,go_lift,openedOn same]
  have prepares : go j1.prepare disk = go j1.prepare (snapshot k) := by
    unfold Command.Job.prepare Command.Job.prepare.system
    rw [show j1.kind = .executable by kernel_rfl]
    simp only [go_bind,(front same).takes,(front (self k)).takes,ok_bind,ite_true,plans,go_pure]
  have parsed : (inv.interpret args : Snapshot _) = pure (DriverStripParity.state true pairPaths) :=
    DriverStripParity.parsed (witnesses k).2.1.domain
  have retain (d : Files) : go (DriverStripParity.state true pairPaths).job.retained d = .ok j1 := by
    rw [go_is,show (DriverStripParity.state true pairPaths).job = j1 by kernel_rfl]; rfl
  unfold referenceFor
  rw [← go_is,← go_is (inv.link args) (snapshot k)]
  unfold Invocation.link
  simp only [parsed,go_bind,go_pure,ok_bind,retain,prepares,go_lift]

/-- No conditions on unrelated paths, the output, or canonicalization.
These outcomes concern the reference. They are conclusions, never input
eligibility requirements or a claim about production linking. -/
theorem outcomes (same : Agrees (snapshot k) disk pairPaths) :
    Ordinary disk pairPaths ∧
    (((System.program j1 : Snapshot _).run disk).map
      (fun p => p.plan.lacks (p.link.key 0 2)) =
      match k with
      | .caller => .ok false
      | .repeated => .error DriverDuplicateRegular.diagnostic
      | .renamed => .ok true) ∧
    referenceFor inv disk args = (match k with
      | .caller => some PC.own
      | .repeated | .renamed => none) := by
  have h := DriverUnifiedScope.inhabited k
  have programs : go (System.program j1) disk = go (System.program j1) (snapshot k) := by
    unfold System.program
    simp only [go_bind,openedOn same,go_lift]
  refine ⟨(pairOn same).1,?_,?_⟩
  · rw [← go_is,programs,go_is,selectionCases h,recognized]
    cases k <;> rfl
  · rw [linksOn same,referenceCases h,recognized]
    cases k <;> rfl

#print axioms openedOn
#print axioms outcomes
end LinkReference.Equivalence.DriverRawEligibility
