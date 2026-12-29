import SystemLazyExample
import SystemImportSettled

/-! The claim is about this link (`asks`), and the files that the command selects are `c.o` and the member that it needs (`loaded`). -/
namespace SystemLazy
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkArchive LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

noncomputable def inputs : List SystemLink.Input := [.archive #[part] false,.object object]
theorem edits : SystemLink.Finish.edit j1.finish o1 "c.o" false caller = .ok object :=
  SystemImport.unchanged (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) reads_object (by cbv) (by cbv)
theorem edits_part : SystemLink.Finish.edit j1.finish o1 "lib.a(f.o)" (j1.finish.excluded "lib.a") member = .ok part := by
  rw [show j1.finish.excluded "lib.a" = false from by kernel_rfl]
  exact SystemImport.unchanged (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) reads_part (by cbv) (by cbv)
theorem compiled_object : go (Command.compiled "c.o" caller) files = .ok () := by rw [go_is,← obj_is]; cbv
theorem compiled_archive : go (Command.compiled "lib.a" library) files = .ok () := by rw [go_is,← lib_is]; cbv
theorem elf_object : SystemLink.isElf caller = true := by rw [← obj_is]; decide_cbv
theorem elf_part : SystemLink.isElf member = true := by rw [← memb_is]; decide_cbv
theorem elf_archive : SystemLink.isElf library = false := by rw [← lib_is]; decide_cbv
theorem kind_object : ((Relr.Elf.Format.of caller).number caller 16 2 == 3) = false := by rw [← obj_is]; decide_cbv
theorem archive_ : CoreLink.Archive.recognizes library = true := by
  show (library.extract 0 8 == _ || _) = true
  rw [← lib_is,magic]; decide +kernel
noncomputable abbrev memb_ : CoreLink.Member := ⟨"f.o","lib.a(f.o)",78,member⟩
theorem loads : go (CoreLink.Archive.load "lib.a" library) files = .ok #[memb_] := by
  have l := lib_read
  rw [lib_is,memb_is] at l
  unfold CoreLink.Archive.load
  simp only [go_bind,go_lift,l]
  change go (Array.mapM (CoreLink.Archive.fetch "lib.a" _) #[⟨"f.o",78,some member,none⟩]) files = _
  rw [go_is]
  kernel_rfl
theorem open_archive : go (System.openInput ⟨j1.finish,o1⟩ (.file "lib.a" (flag 0))) files = .ok (.archive #[part] false) := by
  unfold System.openInput System.openArchive
  have w : (flag 0).whole = false := by kernel_rfl
  simp only [go_bind,file_second,ok_bind,compiled_archive,elf_archive,archive_,loads,go_lift,go_pure,ite_true,Bool.false_eq_true,ite_false,w]
  have only : (#[memb_].toList.filter fun x => SystemLink.isElf x.data) = [memb_] := by
    simp [elf_part]
  rw [only]
  unfold CoreLink.separately
  simp only [List.mapM_cons,List.mapM_nil,edits_part]
  rfl
theorem open_object : go (System.openInput ⟨j1.finish,o1⟩ (.file "c.o" (flag 1))) files = .ok (.object object) := by
  unfold System.openInput System.Reader.object
  simp only [go_bind,file_first,ok_bind,compiled_object,elf_object,kind_object,go_lift,edits,go_pure,ite_true,Bool.false_eq_true,ite_false]
theorem open_all : go (System.openInputs ⟨j1.finish,o1⟩ src.files) files = .ok inputs := by
  rw [named]
  unfold System.openInputs System.openInputs System.openInputs
  simp only [go_bind,open_archive,open_object,ok_bind,go_pure]; rfl
theorem gathers : go (System.gathered j1 src o1) files = .ok inputs := by
  unfold System.gathered
  have l : (o1.lazy && !j1.finish.wrap.isEmpty) = false := by kernel_rfl
  have m : (o1.lazy && inputs.any SystemLink.Lazy.libraries) = false := by kernel_rfl
  simp only [l,m,Bool.false_eq_true,ite_false,go_bind,open_all,ok_bind]
  unfold System.asking
  have k : (o1.lazy || j1.loading.asks.isEmpty || inputs.isEmpty) = true := by kernel_rfl
  simp only [k,ite_true,go_pure]
theorem behinds : go (System.behind j1 src o1 inputs) files = .ok [] := by
  unfold System.behind
  have c : ((o1.lazy || o1.alone || o1.loose.getD (o1.kind == .shared)) && (System.copying j1 src).isEmpty) = true := by kernel_rfl
  simp only [c,ite_true,go_pure]
theorem opens : go (System.opened j1) files = .ok (src,o1,inputs) := by
  unfold System.opened
  have e : inputs.isEmpty = false := rfl
  have c : System.copied (System.copying j1 src) o1 inputs [] = .ok [] := by
    unfold System.copied; rw [show (System.copying j1 src).isEmpty = true from by kernel_rfl]; rfl
  have p : (SystemLink.Input.placeAll 0 (inputs ++ [])).2 ++ (j1.finish.package.map (System.package o1.machine)).toList = inputs := by kernel_rfl
  have q : (do System.exporting j1 (← System.pulling j1 o1 inputs) inputs) = .ok o1 := by
    have u : System.pulling j1 o1 inputs = .ok o1 := by unfold System.pulling; rw [show j1.loading.globs = [] from by kernel_rfl]; rfl
    rw [u]; unfold System.exporting; rw [show j1.finish.exports = none from by kernel_rfl]; rfl
  simp only [go_bind,sources,ok_bind,target,setting,gathers,e,Bool.false_eq_true,ite_false,behinds,go_lift,c,p,q,go_pure]
theorem informs : System.informed j1 o1 inputs = .ok o1 := by
  unfold System.informed
  have d : (o1.lazy || j1.stacked) = true := by kernel_rfl
  have l : j1.finish.loadedOnly = false := by kernel_rfl
  simp only [d,l,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
  kernel_rfl

end SystemLazy
