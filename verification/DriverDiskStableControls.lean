import DriverDiskStableOpened
import DriverTwicePair

/-! A genuine extension and a change at a dependency. Replacing the
caller with a second copy of the callee preserves the raw domain and
the option history, but creates two strong definitions of f. -/
namespace LinkReference.Equivalence.DriverDiskStable
open CoreLink LinkEvaluate DriverGnuDomain DriverPositiveExample DriverStripPair
open DriverRouteEvidence.Witness (j1 src o1)
open DriverStripParity.Controls (paths)
open DriverDomainOpen

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def extra : Files :=
  {PC.files with read := fun p => if p = "unused.o" then some PC.first else PC.files.read p}

theorem nonvacuous :
    PC.files.read "unused.o" = none ∧ extra.read "unused.o" = some PC.first ∧
    Stable extra false ∧ Stable extra true := by
  refine ⟨rfl,rfl,onDisk ?_⟩
  intro p hp
  change (p == "a.o" || p == "b.o") = true at hp
  simp only [Bool.or_eq_true,beq_iff_eq] at hp
  rcases hp with rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩

variable (r : DriverStripPair.Request)

private theorem changedIntake : Intake Clash.files r := by
  constructor <;> rw [go_is] <;> cases r <;> kernel_rfl

private theorem changedBatch : go (System.gathered j1 src o1) Clash.files = .ok Clash.inputs := by
  have member : Domain Clash.files (argv true paths) := Clash.member
  have direct : ∀ p ∈ DriverOpenPair.entries.map Prod.fst, Direct Clash.files p := directOfDomain member
  rw [go_is,gathered j1 src o1 (by kernel_rfl) (by kernel_rfl) DriverOpenPair.named direct]
  let reader : System.Reader := ⟨j1.finish,o1⟩
  have a : edit Clash.files reader "a.o" = .ok Clash.a := Clash.edit_a
  have b : edit Clash.files reader "b.o" = .ok SystemExample.b := PC.edit_b
  change (List.mapM (edit Clash.files reader) ["a.o","b.o"]).map _ = _
  simp only [List.mapM_cons,a,b]
  rfl

private theorem changedOpen :
    go (System.opened (command r)) Clash.files = .ok (src,o1,Clash.inputs) := by
  have front := changedIntake r
  have batch := (gather r (d := Clash.files) Clash.member).trans changedBatch
  unfold System.opened
  simp only [go_bind,front.read,ok_bind,front.target,front.options,batch]
  simp only [go_is]
  cases r <;> kernel_rfl

theorem duplicate : ClashesFor inv Clash.files (raw r) := by
  have both : SystemLink.Request.choose {SystemLink.request o1 with multiple := true}
      (SystemLink.supplied o1 Clash.inputs) = .ok Clash.choice := by
    rw [Clash.chosen_is,← Clash.choice_is]; rfl
  exact .twice (hands r (changedIntake r)) ((go_is _ _).symm.trans (changedOpen r))
    (by rw [DriverRouteEvidence.Witness.agreed_is]; rfl)
    (by kernel_rfl) (by kernel_rfl) both DriverTwicePair.twice.clash

theorem noSelection (p : SystemLink.Meaning.Selection) :
    ¬ AsksSystemFor inv Clash.files (raw r) p := by
  rintro ⟨job,_,made,_,_⟩
  rw [← DriverAuditRefusal.sameJob (hands r (changedIntake r)) job] at made
  have failed := DriverTwicePair.program_error
  rw [← go_is] at failed made
  unfold System.program at failed made
  simp only [go_bind,Clash.opened,changedOpen,ok_bind,go_lift] at failed made
  cases r <;> cases failed.symm.trans made

theorem changed (strip : Bool) :
    Clash.files.read "a.o" ≠ PC.files.read "a.o" ∧
    (∀ p, p ≠ "a.o" → Clash.files.read p = PC.files.read p) ∧
    Domain Clash.files (argv strip paths) ∧
    ClashesFor inv Clash.files (argv strip paths) ∧
    (¬ ∃ p, AsksSystemFor inv Clash.files (argv strip paths) p) ∧
    referenceFor inv Clash.files (argv strip paths) = none ∧
    observe Clash.files (argv strip paths) = none := by
  have member : Domain Clash.files (argv true paths) := Clash.member
  have diff : Clash.files.read "a.o" ≠ PC.files.read "a.o" := by
    intro eq
    have size := congrArg (Option.map ByteArray.size) eq
    revert size
    decide +kernel
  refine ⟨diff,?_,DriverStripParity.toggle member strip,?_⟩
  · intro p hp
    simp [Clash.files,PC.files,hp]
  rw [show argv strip paths = raw (request strip) from by cases strip <;> rfl]
  have clash := duplicate (request strip)
  have refused := reference_clashes_for clash
  exact ⟨clash,fun ⟨p,h⟩ => noSelection _ p h,refused,by rw [observe,refused]; rfl⟩

#print axioms nonvacuous
#print axioms duplicate
#print axioms noSelection
#print axioms changed
end LinkReference.Equivalence.DriverDiskStable
