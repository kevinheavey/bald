import SystemImportRead

/-! `System.opened` for the command. -/
namespace SystemImport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
noncomputable def inputs : List SystemLink.Input := [.object object,.shared shared false]
/-- Without options that change objects, an object is what its file says. -/
theorem unchanged {f : LinkFinish.Options} {o : SystemLink.Options} {name : String} {b : ByteArray} {x : SystemLink.ObjectFile} (wrap : f.wrap.isEmpty = true)
    (exports_ : f.exports = none) (loaded : f.loadedOnly = false) (binds : f.wrapBinds.isEmpty = true) (reads : SystemLink.ObjectFile.read name b = .ok x) (plain : SystemLink.Resolved.plain o x = x)
    (shown : ({x with withheld := false} : SystemLink.ObjectFile) = x) : SystemLink.Finish.edit f o name false b = .ok x := by
  unfold SystemLink.Finish.edit SystemLink.Finish.slim SystemLink.Finish.bound
  simp only [wrap,exports_,loaded,binds,ite_true,Option.isNone_none,Bool.false_and,Bool.false_eq_true,ite_false,pure_bind,Option.getD_none,reads,plain,shown,Functor.map,Except.map]
theorem edits : SystemLink.Finish.edit j1.finish o1 "m.o" false caller = .ok object :=
  unchanged (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) reads_object_ (by cbv) (by cbv)
noncomputable def flag (i : Nat) : ScriptSource.Flags := (((ScriptSource.filesOf src.files)[i]?).map Prod.snd).getD {}
theorem named : src.files = [.file "m.o" (flag 0),.file "l.so" (flag 1)] := by kernel_rfl
theorem disk_object : go (Disk.read "m.o") files = .ok caller := by rw [go_is]; kernel_rfl
theorem disk_library : go (Disk.read "l.so") files = .ok library := by rw [go_is]; kernel_rfl
theorem compiled_object : go (Command.compiled "m.o" caller) files = .ok () := by rw [go_is,← mo_is]; cbv
theorem compiled_library : go (Command.compiled "l.so" library) files = .ok () := by rw [go_is,← so_is]; cbv
theorem elf_object : SystemLink.isElf caller = true := by rw [← mo_is]; decide_cbv
theorem elf_library : SystemLink.isElf library = true := by rw [← so_is]; decide_cbv
theorem kind_object : ((Relr.Elf.Format.of caller).number caller 16 2 == 3) = false := by rw [← mo_is]; decide_cbv
theorem kind_library : ((Relr.Elf.Format.of library).number library 16 2 == 3) = true := by rw [← so_is]; decide_cbv
theorem open_object : go (System.openInput ⟨j1.finish,o1⟩ (.file "m.o" (flag 0))) files = .ok (.object object) := by
  unfold System.openInput System.Reader.object
  simp only [go_bind,disk_object,ok_bind,compiled_object,elf_object,kind_object,go_lift,edits,go_pure,ite_true,Bool.false_eq_true,ite_false]
theorem open_library : go (System.openInput ⟨j1.finish,o1⟩ (.file "l.so" (flag 1))) files = .ok (.shared shared false) := by
  unfold System.openInput System.Reader.object
  have a : (flag 1).static = false := by kernel_rfl
  have b : o1.fixed = false := by kernel_rfl
  have c : (if (flag 1).searched then (System.FilePath.mk "l.so").fileName.getD "l.so" else "l.so") = "l.so" := by kernel_rfl
  have d : SystemLink.named "l.so" = "l.so" := by kernel_rfl
  have e : (flag 1).asNeeded = false := by kernel_rfl
  have f : SystemLink.Finish.library j1.finish o1.lazy shared = shared := by
    unfold SystemLink.Finish.library; rw [show j1.finish.wrap.isEmpty = true from by kernel_rfl]; rfl
  simp only [go_bind,disk_library,ok_bind,compiled_library,elf_library,kind_library,a,b,c,d,e,go_lift,reads_library,f,go_pure,ite_true,Bool.false_eq_true,ite_false]
theorem open_all : go (System.openInputs ⟨j1.finish,o1⟩ src.files) files = .ok inputs := by
  rw [named]
  unfold System.openInputs System.openInputs System.openInputs
  simp only [go_bind,open_object,open_library,ok_bind,go_pure]; rfl
theorem gathers : go (System.gathered j1 src o1) files = .ok inputs := by
  unfold System.gathered
  have l : (o1.lazy && !j1.finish.wrap.isEmpty) = false := by kernel_rfl
  have m : (o1.lazy && inputs.any SystemLink.Lazy.libraries && inputs.any SystemLink.Lazy.offers) = false := by kernel_rfl
  simp only [l,m,Bool.false_eq_true,ite_false,go_bind,open_all,ok_bind]
  unfold System.asking
  have k : (o1.lazy || o1.script.isSome || j1.loading.asks.isEmpty || inputs.isEmpty) = true := by kernel_rfl
  simp only [k,ite_true,go_pure]
theorem behinds : go (System.behind j1 src o1 inputs) files = .ok [] := by
  unfold System.behind
  have c : ((o1.lazy || o1.alone || o1.loose.getD (o1.kind == .shared)) && (System.copying j1 src).isEmpty) = false := by kernel_rfl
  have l : SystemLink.Resolved.shareds inputs = [shared] := by simp [inputs,SystemLink.Resolved.shareds]
  have n : ([shared].flatMap fun lib => lib.needed.map (lib,·)) = [] := by kernel_rfl
  simp only [c,Bool.false_eq_true,ite_false,l]
  unfold Needed.libraries
  simp only [go_bind,n,Needed.follow,go_pure,ok_bind]
  rfl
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
end SystemImport
