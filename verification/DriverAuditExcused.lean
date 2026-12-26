import DriverPositiveExampleControls

/-! A response file changes both the raw arguments and the snapshot. Check the
post-parse disk footprint separately so adding files cannot silently change
the selection or the reference output. -/
namespace LinkReference.Equivalence.DriverAuditExcused
open CoreLink LinkEvaluate DriverPositiveExample
open DriverRouteEvidence.Witness (args stateOf j1 job_ given plugged src o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The interpretation fixes the job and the job fixes the selection,
even if proofs of the remaining premises differ. -/
theorem uniqueSelection {inv d argv p q}
    (left : AsksSystemFor inv d argv p) (right : AsksSystemFor inv d argv q) : p = q := by
  obtain ⟨⟨_,_,first,_,_,_,_⟩,_,hp,_,_⟩ := left
  obtain ⟨⟨_,_,second,_,_,_,_⟩,_,hq,_,_⟩ := right
  cases Except.ok.inj (first.symm.trans second)
  exact Except.ok.inj (hp.symm.trans hq)

/-- Leave even the existence of all other files unknown. -/
def pair : Files := {PC.files with known := fun p => p == "a.o" || p == "b.o"}

private theorem opensPair : go (System.opened j1) pair = .ok (src,o1,PC.inputs) := by
  have read : go j1.read pair = .ok (src,none) := by rw [go_is]; kernel_rfl
  have target : go (System.target src) pair = .ok .x86 := by rw [go_is]; kernel_rfl
  have settings : go (System.settings (System.yielding j1) .x86 none) pair = .ok o1 := by
    rw [go_is]; kernel_rfl
  have gathered : go (System.gathered j1 src o1) pair = .ok PC.inputs := by
    have a : go (System.openInput ⟨j1.finish,o1⟩ (.file "a.o" (PC.flag 0))) pair = .ok (.object PC.a) := by
      have disk : go (Disk.read "a.o") pair = .ok PC.first := by rw [go_is]; kernel_rfl
      have comp : go (Command.compiled "a.o" PC.first) pair = .ok () := by rw [go_is]; kernel_rfl
      unfold System.openInput System.Reader.object
      simp only [go_bind,disk,ok_bind,comp,PC.elf_a,PC.kind_a,go_lift,PC.edit_a,go_pure,ite_true,Bool.false_eq_true,ite_false]
    have b : go (System.openInput ⟨j1.finish,o1⟩ (.file "b.o" (PC.flag 1))) pair = .ok (.object SystemExample.b) := by
      have disk : go (Disk.read "b.o") pair = .ok LinkShared.second := by rw [go_is]; kernel_rfl
      have comp : go (Command.compiled "b.o" LinkShared.second) pair = .ok () := by rw [go_is]; kernel_rfl
      unfold System.openInput System.Reader.object
      simp only [go_bind,disk,ok_bind,comp,PC.elf_b,PC.kind_b,go_lift,PC.edit_b,go_pure,ite_true,Bool.false_eq_true,ite_false]
    have all : go (System.openInputs ⟨j1.finish,o1⟩ src.files) pair = .ok PC.inputs := by
      rw [PC.named]
      unfold System.openInputs System.openInputs System.openInputs
      simp only [go_bind,a,b,ok_bind,go_pure]; rfl
    unfold System.gathered
    simp only [show o1.lazy = false from by kernel_rfl,Bool.false_and,Bool.false_eq_true,ite_false,go_bind,all,ok_bind]
    rw [go_is]; kernel_rfl
  have behind : go (System.behind j1 src o1 PC.inputs) pair = .ok [] := by rw [go_is]; kernel_rfl
  apply Eq.trans _ PC.opens
  unfold System.opened
  simp only [go_bind,read,PC.sources,ok_bind,target,PC.target,settings,PC.setting,gathered,PC.gathers,
    show PC.inputs.isEmpty = false from rfl,Bool.false_eq_true,ite_false,behind,PC.behinds,go_lift,go_pure]

/-- A new command need only establish its front end on its own snapshot.
The remaining disk accesses are confined to the two object paths. -/
theorem replay {disk : Files} {inv : Invocation} {raw : List String}
    (extendsPair : pair.Within disk)
    (expanded : (inv.expand raw : Snapshot _).run disk = .ok args)
    (parsed : (inv.interpret raw : Snapshot _).run disk = .ok stateOf)
    (matchesJob : inv.Matches raw stateOf.job) :
    AsksSystemFor inv disk raw PC.program ∧ referenceFor inv disk raw = some PC.own ∧
    ¬ Excused PC.program := by
  have transfer {α} {x : Snapshot α} {v} (h : go x pair = .ok v) : go x disk = .ok v := by
    rw [go_is] at h ⊢
    exact x.steady extendsPair h
  have opens := transfer opensPair
  have takes : go (System.takes j1) disk = .ok true := transfer (by rw [go_is]; kernel_rfl)
  have kept : go j1.retained disk = .ok j1 := transfer (by rw [go_is]; kernel_rfl)
  have hands : HandsFor inv disk raw stateOf.job := .intro expanded plugged parsed given
    (by kernel_rfl) matchesJob (.inr (by rw [job_]; exact (go_is _ _).symm.trans takes))
  rw [job_] at hands
  have programs : go (System.program j1) disk = .ok PC.program := by
    apply Eq.trans _ PC.programs
    unfold System.program
    simp only [go_bind,opens,PC.opens,ok_bind,go_lift]
  refine ⟨.intro hands ((go_is _ _).symm.trans opens) ((go_is _ _).symm.trans programs)
    PC.covers PC.within, ?_, PC.unexcused⟩
  have plans : go (System.plan j1) disk = go (System.plan j1) PC.files := by
    unfold System.plan
    simp only [go_bind,go_lift,opens,PC.opens]
  have prepares : go j1.prepare disk = go j1.prepare PC.files := by
    obtain ⟨n,plan,_⟩ := PC.planned
    unfold Command.Job.prepare Command.Job.prepare.system
    rw [show j1.kind = .executable from by kernel_rfl]
    simp only [go_bind,takes,PC.takes,ok_bind,ite_true,plans,plan,go_pure]
  have original : go (Invocation.gnu.interpret args) PC.files = .ok stateOf := by rw [go_is]; kernel_rfl
  have parse : go (inv.interpret raw) disk = .ok stateOf := (go_is _ _).trans parsed
  apply Eq.trans _ PC.refers
  unfold referenceFor
  rw [← go_is,← go_is (Invocation.gnu.link args)]
  unfold Invocation.link
  simp only [go_bind,parse,original,ok_bind,job_,kept,PC.kept_job,prepares,go_lift,go_pure]

#print axioms uniqueSelection
#print axioms replay
end LinkReference.Equivalence.DriverAuditExcused
