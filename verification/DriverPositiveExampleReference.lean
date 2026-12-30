import DriverPositiveExampleFinish
import SystemExampleWhole
import DriverPositiveExampleMeans
import DriverPositiveExampleAudit

/-! Reassemble the stages and run the last stage on the very same file. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DriverRouteEvidence.Witness (args stateOf j1 job_ given plugged words src o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

private theorem links {inv : Invocation} {files : Files} {args : List String} {s : Command.State} {j : Command.Job} {x : SystemLink.Image} {stage : LinkFinish.Stage} {n : Command.Notes}
    {b : ByteArray} {y : LinkFinish.Outcome} (asked : go (inv.interpret args) files = .ok s) (kept : go s.job.retained files = .ok j)
    (prepared : go j.prepare files = .ok ⟨.system x,stage,n⟩) (made : SystemLink.Meaning.emit x n.named = .ok b)
    (ran : stage.run Command.fixedBytes b = .ok y) : referenceFor inv files args = some y.file := by
  have built : (⟨.system x,stage,n⟩ : Command.Planned).build Command.fixedBytes = .ok y := by
    unfold Command.Planned.build
    change (SystemLink.Meaning.emit x n.named >>= _) = _
    rw [made]; exact ran
  unfold referenceFor
  rw [← go_is]
  unfold Invocation.link
  simp only [go_bind,asked,ok_bind,kept,prepared,go_lift,built,go_pure]
  rfl

-- The arguments expand without disk reads and the parsed state has no
-- separate inputs. Transfer the witness parse to either file snapshot.
private theorem interpreted (fs : Files) : go (Invocation.gnu.interpret args) fs = .ok stateOf := by
  have expanded : (CoreLink.Command.expand .gnu 16 args : Snapshot _) = pure words := by kernel_rfl
  have h := DriverRouteEvidence.Witness.interprets
  rw [← go_is] at h
  change go (Command.interpret args) fs = _
  simp only [Command.interpret,go_bind,expanded,ok_bind,go_lift,go_pure] at h ⊢
  generalize (Command.parse Command.defaults words >>= Command.State.finish) = result at h ⊢
  cases result with
  | error => cases h
  | ok s =>
    rw [ok_bind] at h ⊢
    cases e : go (Command.absent s.separate) LinkShared.Run.files <;> rw [e] at h
    · cases h
    · rw [ok_bind] at h
      cases Except.ok.inj h
      rw [show stateOf.separate = [] from by kernel_rfl,Command.absent,go_pure,ok_bind]

both_examples
open SystemExample (emit_ok emits_fine no_failures prepare_ok)
theorem prepares : SystemLink.prepare o1 inputs = .ok image := prepare_ok settles trims earlies plans builds (by kernel_rfl)

theorem emits_ : image.emit = .ok own := emit_ok writes (file_is ▸ audited)
theorem image_options : image.plan.options = fate.options := by kernel_rfl
theorem image_link : image.plan.link = fate.link := by kernel_rfl
theorem image_atoms : image.plan.atoms = atoms.toArray := by kernel_rfl
theorem image_machine : image.machine = .x86 := by decide_cbv
theorem image_program : Selection.ofPlan image.plan (System.named inputs image.plan.link) = program := by
  unfold Selection.ofPlan
  rw [image_options,image_link,image_atoms]; rfl
theorem startup_same : places.startup = image.startup := by decide_cbv
theorem paired_same : places.paired = places := by
  have none_ : (places.startup.all fun (a,b) => a == b) = true ∧ places.edge["__rela_iplt_start"]? = none ∧ places.edge["__rela_iplt_end"]? = none :=
    ⟨by decide_cbv,by decide_cbv,by decide_cbv⟩
  unfold Places.paired
  simp only [none_]; rfl
theorem layout_same : ofLayout image program view own = places := by rw [← file_is,program_is]; exact places_is
theorem opens_own : File.open own places.startup = .ok opened := by rw [startup_same,← file_is]; exact opensFile
/-- The Lean linker checks its file against `Means`, and finds nothing. -/
theorem emits_means : SystemLink.Meaning.emit image (System.named inputs image.plan.link) = .ok own := by
  refine emits_fine emits_ (v := view) (by rw [image_machine,← file_is]; exact views) ?_
  rw [image_program,layout_same,paired_same]
  exact no_faults (no_failures opens_own (by rw [case_is]; exact all_right)) opens_own (Case.bounded_started opens_own rfl)
theorem kept_job : go j1.retained files = .ok j1 := by
  unfold Command.Job.retained
  have : (!j1.given.contains "--retain-symbols-file") = true := by kernel_rfl
  simp only [this,ite_true,go_pure]
reach unsupported from LinkReferenceSystem in LinkReference.System
theorem allowed : j1.refuse (Command.foreignSettings ++ unsupported) = .ok () := by kernel_rfl
theorem planned : ∃ n, go (System.plan j1) files = .ok (image,SystemLink.Finish.stage j1.finish image,n) ∧ n.named = System.named inputs image.plan.link := by
  have l : j1.finish.loadedOnly = false := by kernel_rfl
  have i : j1.finish.icf = none := by kernel_rfl
  have r : o1.report = false := by kernel_rfl
  have s : System.strictly j1 (o1.execStack && !o1.execStack) image = .ok () := by
    unfold System.strictly
    rw [show (o1.execStack && !o1.execStack) = false from by simp,show j1.reports.strictCode = false from by kernel_rfl]; rfl
  unfold System.plan
  simp only [l,Bool.false_eq_true,ite_false,go_bind,go_lift,allowed,ok_bind,opens,i]
  simp only [bind,Except.bind,pure,Except.pure,informs,prepares,s,r,Bool.false_eq_true,ite_false]
  exact ⟨_,rfl,rfl⟩

theorem takes : go (System.takes j1) files = .ok true := by rw [go_is]; kernel_rfl

theorem prepared : ∃ n, go j1.prepare files = .ok ⟨.system image,SystemLink.Finish.stage j1.finish image,n⟩ ∧
    n.named = System.named inputs image.plan.link := by
  obtain ⟨n,plan,named⟩ := planned
  refine ⟨n,?_,named⟩
  unfold Command.Job.prepare Command.Job.prepare.system
  rw [show j1.kind = .executable from by kernel_rfl]
  simp only [go_bind,takes,ok_bind,ite_true,plan,go_pure]

theorem referenceOf {inv : Invocation}
    (asked : go (inv.interpret args) files = .ok stateOf) : referenceFor inv files args = some own := by
  obtain ⟨n,ready,named⟩ := prepared
  obtain ⟨y,run,same⟩ := runs
  have kept : go stateOf.job.retained files = .ok j1 := by rw [job_]; exact kept_job
  have made : SystemLink.Meaning.emit image n.named = .ok own := by rw [named]; exact emits_means
  exact (links asked kept ready made run).trans (congrArg some same)

theorem refers : referenceFor .gnu files args = some own := referenceOf (interpreted files)
end_examples

end LinkReference.Equivalence.DriverPositiveExample
