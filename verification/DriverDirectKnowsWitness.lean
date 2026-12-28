import DriverDirectKnows
import DriverRegularKeepPair
import DriverDirectChooseWitness

/-! Check the returned regular winner walk on two decoded ET_REL files
with a live cross-file PC32 call. No table of homes is supplied. -/
namespace LinkReference.Equivalence.DriverDirectKnows.Witness
open SystemLink SystemLink.Meaning SystemLink.Stages DriverRegularKeep
open DriverGnuDomain (argv inv pc)
open DriverRegularKeep.Pair (pair)
open DriverPositiveExample.PC (program files bfd)
open DriverHomePair (target)
open DriverDirectChoose (options)
open DriverRouteEvidence.Witness (o1)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem run :
    (driven (calls options true)).select files (argv true ["a.o","b.o"]) = some pair := by
  rw [DriverDirectChoose.settings]
  exact Pair.run

theorem winners :
    (pair.binding (program.link.name DriverHomePair.entry)).winner = some (0,1) ∧
    (pair.binding (program.link.name target)).winner = some (1,1) := by
  change (DriverTwicePair.walk o1.multiple (DriverTwicePair.rows [DriverPositiveExample.PC.a,
    SystemExample.b]) _).winner = _ ∧
    (DriverTwicePair.walk o1.multiple (DriverTwicePair.rows [DriverPositiveExample.PC.a,
    SystemExample.b]) _).winner = _
  rw [DriverTwicePair.Model.callerRows,DriverTwicePair.ordinary.2.2.2.2,
    DriverHomePair.lookup.2.2.2.1,show program.link.name DriverHomePair.entry = "_start" by kernel_rfl]
  exact ⟨rfl,rfl⟩

theorem rows : ∀ k ∈ required program, Regular program k := by
  have start : Regular program DriverHomePair.entry := ⟨⟨0,1,by kernel_rfl⟩,by kernel_rfl⟩
  have call : Regular program target :=
    ⟨⟨1,1,DriverHomePair.lookup.2.2.2.2.1⟩,by kernel_rfl⟩
  intro k mem
  rw [← used Pair.exactPair,DriverHomePair.used] at mem
  split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  · rcases mem with rfl | rfl
    · exact start
    · exact call
  · subst k
    exact start

private theorem keepsCaller (c : Chosen) :
    (DriverRegularKeep.observed pair c).keeps program (0,1) = true :=
  (Pair.exactPair.rows c 0 1 (by decide +kernel)).mpr
    ((Pair.exactPair.sections _).mp Pair.controls.2.1)

theorem positive :
    ¬ Excused program ∧
    Chose (meaning Pair.meaning) files (argv true ["a.o","b.o"]) program [] (mask pair) pair ∧
    (seen pair).used program = [DriverHomePair.entry,target] ∧
    (seen pair).homes["f"]? = some (.inside ("b.o",0) 1 0) ∧
    mask pair (0,1) = true ∧ mask pair (1,1) = true := by
  have linked : Linked (meaning Pair.meaning) files (argv true ["a.o","b.o"]) program :=
    ⟨pc,bfd.1,by
      change (referenceFor inv files DriverRouteEvidence.Witness.args).isSome = true
      rw [bfd.2.1]
      rfl⟩
  have ok := chose linked run rows
  have same := (witnesses run ok).2.2
  have caller := Pair.controls.2.1
  have used : (seen pair).used program = [DriverHomePair.entry,target] := by
    have yes : (seen pair).keeps program (0,1) = true := keepsCaller (base pair)
    rw [DriverHomePair.used,ite_eq_left yes]
  refine ⟨bfd.2.2,ok,used,?_,caller,Pair.controls.2.2.1⟩
  have fit : (seen pair).Fits (program.grown []) := ok.knows.2.1
  rw [same.identity] at fit
  have home := fit.home (k := target) (by rw [used]; simp)
  rw [DriverHomePair.lookup.2.2.2.1,DriverHomePair.home.1] at home
  exact home

/-- Keeping the same objects and marks while losing the winner for f
fails the definitions check. This perturbed report is not a run. -/
noncomputable def missing : Run :=
  {pair with binding := fun name => if name = "f" then ({} : DriverTwicePair.Walk) else pair.binding name}

theorem rejectsMissing :
    mask missing = mask pair ∧ target ∈ (seen missing).moved program ∧
    ¬ (seen missing).Fits program := by
  have used : target ∈ (seen missing).used program := by
    have yes : (seen missing).keeps program (0,1) = true := keepsCaller (base missing)
    rw [DriverHomePair.used,ite_eq_left yes]
    simp
  have name : "f" ∈ spellings missing := by
    change "f" ∈ (DriverTwicePair.rows [DriverPositiveExample.PC.a,SystemExample.b]).flatten.map
      CoreLink.Offer.name
    rw [DriverTwicePair.Model.callerRows]
    simp
  have absent : (seen missing).homes["f"]? = some .missing := by
    change (table missing (spellings missing))["f"]? = _
    rw [lookup name]
    rfl
  have wrong : (seen missing).homes[program.link.name target]? ≠ some (Chosen.home program target) := by
    rw [DriverHomePair.lookup.2.2.2.1,DriverHomePair.home.1,absent]
    simp
  exact ⟨rfl,List.mem_filter.mpr ⟨used,by simpa [Chosen.home] using wrong⟩,
    fun fit => wrong (fit.home used)⟩

#print axioms run
#print axioms winners
#print axioms rows
#print axioms positive
#print axioms rejectsMissing
end LinkReference.Equivalence.DriverDirectKnows.Witness
