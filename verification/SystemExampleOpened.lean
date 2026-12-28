import SystemExampleInputs

/-! `System.opened` for the command. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
noncomputable def flag (i : Nat) : ScriptSource.Flags := (((ScriptSource.filesOf src.files)[i]?).map Prod.snd).getD {}
theorem named : src.files = [.file "a.o" (flag 0),.file "b.o" (flag 1)] := by kernel_rfl
theorem disk_a : go (Disk.read "a.o") files = .ok first := by rw [go_is]; kernel_rfl
theorem disk_b : go (Disk.read "b.o") files = .ok second := by rw [go_is]; kernel_rfl
-- Use the packed digits directly so checking the LTO markers does not
-- traverse an object's byte array afresh for every character.
section
reach digit digits from LinkSharedFiles in LinkShared.Run
private theorem packedBytes (b : ByteArray) (n : Nat) (h : digits b.data.toList = n) :
    bytes b = fun p => n >>> (8*p) % 256 := by
  funext p
  rw [← h,← digit,Array.getElem?_toList]
  unfold bytes
  by_cases lt : p < b.size
  · rw [dite_eq_left lt,Array.getElem?_eq_getElem (show p < b.data.size from lt)]; rfl
  · rw [dite_eq_right lt,Array.getElem?_eq_none (show b.data.size ≤ p from Nat.le_of_not_lt lt)]; rfl

theorem comp_a : go (Command.compiled "a.o" first) files = .ok () := by
  rw [go_is]
  simp only [Command.compiled,Command.isBitcode,Command.slim,number,packedBytes first oneNumber (by kernel_rfl)]
  kernel_rfl
theorem comp_b : go (Command.compiled "b.o" second) files = .ok () := by
  rw [go_is]
  simp only [Command.compiled,Command.isBitcode,Command.slim,number,packedBytes second twoNumber (by kernel_rfl)]
  kernel_rfl
end
theorem elf_a : SystemLink.isElf first = true := by decide +kernel
theorem elf_b : SystemLink.isElf second = true := by decide +kernel
theorem kind_a : ((Relr.Elf.Format.of first).number first 16 2 == 3) = false := by decide +kernel
theorem kind_b : ((Relr.Elf.Format.of second).number second 16 2 == 3) = false := by decide +kernel
theorem open_a : go (System.openInput ⟨j1.finish,o1⟩ (.file "a.o" (flag 0))) files = .ok (.object a) := by
  unfold System.openInput System.Reader.object
  simp only [go_bind,disk_a,ok_bind,comp_a,elf_a,kind_a,go_lift,edit_a,go_pure,ite_true,Bool.false_eq_true,ite_false]
theorem open_b : go (System.openInput ⟨j1.finish,o1⟩ (.file "b.o" (flag 1))) files = .ok (.object b) := by
  unfold System.openInput System.Reader.object
  simp only [go_bind,disk_b,ok_bind,comp_b,elf_b,kind_b,go_lift,edit_b,go_pure,ite_true,Bool.false_eq_true,ite_false]
theorem open_all : go (System.openInputs ⟨j1.finish,o1⟩ src.files) files = .ok inputs := by
  rw [named]
  unfold System.openInputs System.openInputs System.openInputs
  simp only [go_bind,open_a,open_b,ok_bind,go_pure]; rfl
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
end SystemExample
