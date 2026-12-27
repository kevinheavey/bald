import SystemImportOpened

/-! A GNU final link of two regular objects. The second supplies the PLT call in
the first, but neither supplies the GOT load from the same text section. -/
namespace DriverMissingStrong.Pair
open SystemImport (caller object reads_object_ unchanged elf_object kind_object)
open LinkShared.Run (two two_is)
open LinkShared (second)
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
def files : CoreLink.Files where
  read p := if p = "m.o" then some SystemImport.caller else if p = "b.o" then some LinkShared.second else none
def args : List String := ["-shared","-z","defs","-z","noexecstack","-o","out","m.o","b.o"]
computed parsed : ResultOf Command.State := (Command.interpret args : Snapshot _).run files
computed j1 : Command.Job := SystemImport.jobOf parsed
-- Check the entire read once. Computing the state field by field repeats
-- the file walk for every search directory and input flag.
noncomputable abbrev src : ScriptSource.State :=
  { dirs := SystemImport.src.dirs
    inputs := #[.file "m.o" {}, .file "b.o" {}] }
theorem sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
theorem src_is : SystemImport.st ((j1.read : Snapshot _).run files) = src := by
  rw [← go_is,sources]; rfl
theorem target : go (System.target src) files = .ok .x86 := by rw [go_is]; kernel_rfl
computed o1 : SystemLink.Options := SystemImport.opt ((System.settings (System.yielding j1) .x86 none : Snapshot _).run files)
theorem setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by rw [go_is]; kernel_rfl

-- Use the same bytewise reader for both files.
theorem two_extract (i j : Nat) : two.extract i j =
    ⟨((List.range (min j two.size - i)).map fun k => UInt8.ofNat (bytes two (i+k))).toArray⟩ :=
  SystemImport.extract_bytes two i j
attribute [local cbv_eval] two_extract
evaluated readB : ResultOf SystemLink.ObjectFile := SystemLink.ObjectFile.read "b.o" two
evaluated b : SystemLink.ObjectFile := SystemImport.objectOf readB
theorem read_b : SystemLink.ObjectFile.read "b.o" second = .ok b := by
  rw [← two_is,readB_is,← b_is]; rfl

noncomputable def inputs : List SystemLink.Input := [.object SystemImport.object,.object b]
theorem edits : SystemLink.Finish.edit j1.finish o1 "m.o" false caller = .ok object :=
  unchanged (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) reads_object_ (by cbv) (by cbv)
noncomputable def flag (i : Nat) : ScriptSource.Flags := (((ScriptSource.filesOf src.files)[i]?).map Prod.snd).getD {}
theorem named : src.files = [.file "m.o" (flag 0),.file "b.o" (flag 1)] := by kernel_rfl
theorem disk_m : go (Disk.read "m.o") files = .ok caller := by rw [go_is]; kernel_rfl
theorem compiled_m : go (Command.compiled "m.o" caller) files = .ok () := by rw [go_is,← SystemImport.mo_is]; cbv
theorem open_object : go (System.openInput ⟨j1.finish,o1⟩ (.file "m.o" (flag 0))) files = .ok (.object object) := by
  unfold System.openInput System.Reader.object
  simp only [go_bind,disk_m,ok_bind,compiled_m,elf_object,kind_object,go_lift,edits,go_pure,ite_true,Bool.false_eq_true,ite_false]
theorem disk_b : go (Disk.read "b.o") files = .ok second := by rw [go_is]; kernel_rfl
theorem comp_b : go (Command.compiled "b.o" second) files = .ok () := by rw [go_is,← two_is]; cbv
theorem elf_b : SystemLink.isElf second = true := by rw [← two_is]; decide_cbv
theorem kind_b : ((Relr.Elf.Format.of second).number second 16 2 == 3) = false := by rw [← two_is]; decide_cbv
theorem edit_b : SystemLink.Finish.edit j1.finish o1 "b.o" false second = .ok b :=
  unchanged (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) read_b (by cbv) (by cbv)
theorem open_b : go (System.openInput ⟨j1.finish,o1⟩ (.file "b.o" (flag 1))) files = .ok (.object b) := by
  unfold System.openInput System.Reader.object
  simp only [go_bind,disk_b,ok_bind,comp_b,elf_b,kind_b,go_lift,edit_b,go_pure,ite_true,Bool.false_eq_true,ite_false]
theorem open_all : go (System.openInputs ⟨j1.finish,o1⟩ src.files) files = .ok inputs := by
  rw [named]
  unfold System.openInputs System.openInputs System.openInputs
  simp only [go_bind,open_object,open_b,ok_bind,go_pure]; rfl
theorem gathers : go (System.gathered j1 src o1) files = .ok inputs := by
  unfold System.gathered
  have l : (o1.lazy && !j1.finish.wrap.isEmpty) = false := by kernel_rfl
  have m : (o1.lazy && inputs.any SystemLink.Lazy.libraries) = false := by kernel_rfl
  simp only [l,m,Bool.false_eq_true,ite_false,go_bind,open_all,ok_bind]
  unfold System.asking
  have k : (o1.lazy || j1.loading.asks.isEmpty || inputs.isEmpty) = true := by kernel_rfl
  simp only [k,ite_true,go_pure]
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
end DriverMissingStrong.Pair
