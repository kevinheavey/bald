import SystemExportRead

/-! `System.opened` for the command. -/
namespace SystemExport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
noncomputable def inputs : List SystemLink.Input := [.object object]
noncomputable def flag : ScriptSource.Flags := (((ScriptSource.filesOf src.files)[0]?).map Prod.snd).getD {}
theorem named : src.files = [.file "e.o" flag] := by kernel_rfl
theorem disk : go (Disk.read "e.o") files = .ok objectFile := by rw [go_is]; kernel_rfl
theorem plain_ : go (Command.compiled "e.o" objectFile) files = .ok () := by rw [go_is,← eo_is]; cbv
theorem elf_object : SystemLink.isElf objectFile = true := by rw [← eo_is]; decide_cbv
theorem kind_object : ((Relr.Elf.Format.of objectFile).number objectFile 16 2 == 3) = false := by rw [← eo_is]; decide_cbv
theorem edits : SystemLink.Finish.edit j1.finish o1 "e.o" false objectFile = .ok object :=
  SystemImport.unchanged (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) reads_object_ (by cbv) (by cbv)
theorem opens_file : go (System.openInput ⟨j1.finish,o1⟩ (.file "e.o" flag)) files = .ok (.object object) := by
  unfold System.openInput System.Reader.object
  simp only [go_bind,disk,ok_bind,plain_,elf_object,kind_object,go_lift,edits,go_pure,ite_true,Bool.false_eq_true,ite_false]
theorem gathers : go (System.gathered j1 src o1) files = .ok inputs := by
  unfold System.gathered
  have l : (o1.lazy && !j1.finish.wrap.isEmpty) = false := by kernel_rfl
  have k : (o1.lazy || o1.script.isSome || j1.loading.asks.isEmpty || inputs.isEmpty) = true := by kernel_rfl
  simp only [l,Bool.false_eq_true,ite_false,go_bind,named]
  unfold System.openInputs System.openInputs
  simp only [go_bind,opens_file,ok_bind,go_pure]
  have m : (o1.lazy && inputs.any SystemLink.Lazy.libraries) = false := by kernel_rfl
  change go (if (o1.lazy && inputs.any SystemLink.Lazy.libraries) = true then _ else _) files = _
  simp only [m,Bool.false_eq_true,ite_false]
  unfold System.asking
  change go (if (o1.lazy || o1.script.isSome || j1.loading.asks.isEmpty || inputs.isEmpty) = true then _ else _) files = _
  simp only [k,ite_true,go_pure]; rfl
theorem behinds : go (System.behind j1 src o1 inputs) files = .ok [] := by rw [go_is]; kernel_rfl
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
end SystemExport
