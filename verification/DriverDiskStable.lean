import DriverExcusePair
import DriverOpenPair
import DriverStripPair

/-! The GNU reference on the two PC32 objects. Only their known bits and
reads are fixed. The snapshot used to check the command leaves every other
lookup unknown, and even the two canonical names can be chosen by the caller.
No assertion about execution of the Rust driver is assumed. -/
namespace LinkReference.Equivalence.DriverDiskStable
open CoreLink LinkEvaluate DriverGnuDomain DriverPositiveExample DriverStripPair
open DriverOpenPair (Raw entries)
open DriverRouteEvidence.Witness (j1 src o1)
open DriverStripParity.Controls (paths staticPair)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

variable {d : Files} (r : DriverStripPair.Request)

/-- The disk-dependent prefix, before reading the batch of objects. -/
structure Intake (d : Files) (r : DriverStripPair.Request) : Prop where
  takes : go (System.takes (command r)) d = .ok true
  read : go (command r).read d = .ok (src,none)
  target : go (System.target src) d = .ok .x86
  options : go (System.settings (System.yielding (command r)) .x86 none) d = .ok o1

theorem intake (h : Raw d) : Intake d r := by
  let record := fun name => {DriverAuditExcused.pair with canonical := name}
  have within : (record d.canonical).Within d := by
    intro p hp
    change (p == "a.o" || p == "b.o") = true at hp
    simp only [Bool.or_eq_true,beq_iff_eq] at hp
    rcases hp with rfl | rfl
    · exact ⟨h.knownA,h.readA,rfl⟩
    · exact ⟨h.knownB,h.readB,rfl⟩
  have transfer {α} {x : Snapshot α} {v}
      (ok : (fun name => x.run (record name)) = fun _ => .ok v) : go x d = .ok v :=
    (go_is _ _).trans (x.steady within (congrFun ok d.canonical))
  refine ⟨?_,?_,(go_is _ _).trans h.batch.target,?_⟩ <;>
    apply transfer <;> unfold record <;> cases r <;> kernel_rfl

theorem kept (d : Files) : go (command r).retained d = .ok (command r) := by
  rw [go_is]; cases r <;> rfl

theorem settingsOn (d : Files) :
    (do
      let s ← inv.interpret (raw r)
      let j ← s.job.retained
      pure (j.finish.strip,j.given) : Snapshot _).run d = .ok (mode r,history r) := by
  rw [DriverStripPair.interpret]; cases r <;> rfl

theorem hands (front : Intake d r) : HandsFor inv d (raw r) (command r) := by
  have expansionOn (disk : Files) :
      (inv.expand (raw r) : Snapshot _).run disk = .ok (raw r) := by
    have eq : (inv.expand (raw r) : Snapshot _).run = fun _ => .ok (raw r) := by
      cases r <;> kernel_rfl
    exact congrFun eq disk
  obtain ⟨⟨expand,plugins_,parse,given,icf,match_,_⟩,_,_,_,_⟩ := asked r
  rw [expansionOn] at expand
  rw [DriverStripPair.interpret] at parse
  cases expand
  cases parse
  exact .intro (words := raw r) (s := parsed r) (expansionOn d) plugins_
    (by rw [DriverStripPair.interpret]; rfl) given icf match_
    (.inr ((go_is _ _).symm.trans front.takes))

open DriverDomainOpen in
theorem gather (member : Domain d (argv true paths)) :
    go (System.gathered (command r) src o1) d = go (System.gathered j1 src o1) d := by
  have direct : ∀ p ∈ entries.map Prod.fst, Direct d p := directOfDomain member
  rw [go_is,go_is,gathered _ _ _ staticPair.2.2.2 (by rfl) DriverOpenPair.named direct,
    gathered _ _ _ staticPair.2.2.2 (by kernel_rfl) DriverOpenPair.named direct,
    funext (sameEdit r d)]

theorem opensOn (h : Raw d) : go (System.opened (command r)) d = .ok (src,o1,PC.inputs) := by
  have front := intake r h
  have batch := (gather r (d := d) h.domain).trans ((go_is _ _).trans h.batch.gathered)
  have back (disk : Files) : go (System.behind (command r) src o1 PC.inputs) disk = .ok [] := by
    rw [go_is]; cases r <;> rfl
  have base := intake r (d := PC.files) ⟨rfl,rfl,rfl,rfl⟩
  have original := gather r (d := PC.files) DriverStripParity.Controls.stripped
  apply Eq.trans _ (opens r)
  unfold System.opened
  simp only [go_bind,front.read,base.read,ok_bind,front.target,base.target,front.options,
    base.options,batch,original,PC.gathers,show PC.inputs.isEmpty = false from rfl,
    Bool.false_eq_true,ite_false,back,go_lift,go_pure]

theorem selects (h : Raw d) : go (System.program (command r)) d = .ok PC.program := by
  unfold System.program
  simp only [go_bind,opensOn r h,ok_bind,go_lift,informs]
  change (SystemLink.settleNames o1 PC.inputs).bind _ = _
  rw [PC.settles]
  change (SystemLink.trim PC.inputs PC.fate PC.index).bind _ = _
  rw [PC.trims]; rfl

theorem asks (h : Raw d) : AsksSystemFor inv d (raw r) PC.program :=
  .intro (hands r (intake r h)) ((go_is _ _).symm.trans (opensOn r h))
    ((go_is _ _).symm.trans (selects r h)) PC.covers PC.within

/-- Keep the job for this particular history throughout planning and
finishing. Equal selection alone would not imply equal finished bytes. -/
theorem linksOn (h : Raw d) : referenceFor inv d (raw r) = some (output r) := by
  have plans : go (System.plan (command r)) d = go (System.plan (command r)) PC.files := by
    unfold System.plan
    simp only [go_bind,go_lift,opensOn r h,opens]
  have prepares : go (command r).prepare d = go (command r).prepare PC.files := by
    obtain ⟨n,plan,_⟩ := planned r
    unfold Command.Job.prepare Command.Job.prepare.system
    rw [show (command r).kind = .executable from by rfl]
    simp only [go_bind,(intake r h).takes,takes,ok_bind,ite_true,plans,plan,go_pure]
  apply Eq.trans _ (links r)
  unfold referenceFor
  rw [← go_is,← go_is (inv.link (raw r)) PC.files]
  unfold Invocation.link
  have retain (disk : Files) : go (parsed r).job.retained disk = .ok (command r) := kept r disk
  simp only [DriverStripPair.interpret,go_bind,go_pure,ok_bind,retain,prepares,go_lift]

#print axioms settingsOn
#print axioms opensOn
#print axioms selects
#print axioms asks
#print axioms linksOn
end LinkReference.Equivalence.DriverDiskStable
