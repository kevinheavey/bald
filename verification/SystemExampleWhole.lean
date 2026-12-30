import SystemExampleLinked

/-! The Lean linker links the command: every stage succeeds, also the last one, and the output is `own`. So the assumptions about the Lean linker in the
claims of the stages hold together (`linked`). -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run LinkReference.Equivalence
open SystemLink.Meaning
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
theorem image_options : image.plan.options = fate.options := by kernel_rfl
theorem image_link : image.plan.link = fate.link := by kernel_rfl
theorem image_atoms : image.plan.atoms = atoms.toArray := by kernel_rfl
theorem image_machine : image.machine = .x86 := by decide_cbv
theorem image_program : Selection.ofPlan image.plan (System.named inputs image.plan.link) = program := by
  unfold Selection.ofPlan
  rw [image_options,image_link,image_atoms]; rfl
theorem no_failures {p : Selection} {w : Places} {b : ByteArray} {f : File} (o : File.open b w.startup = .ok f)
    (all : ∀ c ∈ Case.conditions ⟨p.grown [],w,f⟩, c.2 = true) : failures p w b = .ok [] := by
  have none_ : (Case.conditions ⟨p.grown [],w,f⟩).filter (!·.2) = [] := List.filter_eq_nil_iff.mpr fun c mem => by rw [all c mem]; decide
  unfold failures
  rw [o]
  change Except.ok (((Case.conditions ⟨p.grown [],w,f⟩).filter (!·.2)).map (·.1)) = _
  rw [none_]; rfl
theorem emits_fine {x : SystemLink.Image} {named : List Nat} {b : ByteArray} {v : SystemLink.View} (e : x.emit = .ok b)
    (r : SystemLink.View.read b x.machine x.startup = .ok v)
    (f : faults (Selection.ofPlan x.plan named) (ofLayout x (Selection.ofPlan x.plan named) v b).paired b = .ok []) : SystemLink.Meaning.emit x named = .ok b := by
  unfold SystemLink.Meaning.emit SystemLink.Meaning.checked
  rw [e]
  by_cases c : SystemLink.Meaning.Covers x.plan.options = true
  · simp only [c,ite_true,bind,Except.bind,r,f]; rfl
  · simp only [c,bind,Except.bind]; rfl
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
  exact no_faults (no_failures opens_own (by rw [case_is]; exact all_right)) opens_own
    (by rw [case_is]; exact Case.bounded_unloaded (by decide_cbv))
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
end SystemExample
