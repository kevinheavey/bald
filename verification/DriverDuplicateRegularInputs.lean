import DriverDuplicateRegularObject
import SystemExampleReadSecond

/-! The strict static command and its two opened regular objects. -/
namespace LinkReference.Equivalence.DriverDuplicateRegular
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

open LinkShared (second)
open SystemExample (b read_b)

def files : Files where
  read p := if p = "a.o" then some first else if p = "b.o" then some second else none

theorem distinct : a.bytes.size ≠ b.bytes.size := by
  change one.size ≠ LinkShared.Run.two.size
  rw [show one = first from packed.2,LinkShared.Run.two_size]
  decide +kernel

def args := ["-static","-z","noexecstack","-o","out","a.o","b.o"]
abbrev inv := Invocation.driver "ld.bfd"
open SystemExample (jobOf st opt)
computed parsed : ResultOf Command.State := (inv.interpret args : Snapshot _).run files
computed j1 : Command.Job := jobOf parsed
-- The strict command opens the same paths with the same search directories.
-- Check that fact on this disk once, then project the source state.
noncomputable abbrev src : ScriptSource.State := SystemExample.src
private theorem read_src : (j1.read : Snapshot _).run files = .ok (src,none) := by kernel_rfl
theorem src_is : st ((j1.read : Snapshot _).run files) = src := congrArg st read_src
theorem sources : go j1.read files = .ok (src,none) := (go_is _ _).trans read_src
theorem target : go (System.target src) files = .ok .x86 := by rw [go_is]; kernel_rfl
computed o1 : SystemLink.Options := opt ((System.settings (System.yielding j1) .x86 none : Snapshot _).run files)
theorem setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by rw [go_is]; kernel_rfl
abbrev words : List String := args
theorem plugged : plugins words := by
  have no : words.all (fun w => !(w.startsWith "-plugin-opt" || w.startsWith "--plugin-opt")) = true := by decide_cbv
  intro w hw o
  have := List.all_eq_true.mp no w hw
  rcases o with o | o <;> simp [o] at this
noncomputable def stateOf : Command.State := match parsed with | .ok s => s | .error _ => {job := {inputs := [],output := ""}}
theorem job_ : stateOf.job = j1 := by kernel_rfl
theorem given : ∀ o ∈ stateOf.job.given, o ∉ unshared := by
  have none_ : stateOf.job.given.all (fun o => !unshared.contains o) = true := by decide +kernel
  intro o mem no
  have := List.all_eq_true.mp none_ o mem
  simp [no] at this

theorem hands : HandsFor inv files args j1 := by
  rw [← job_]
  exact .intro (words := words) (s := stateOf) (by kernel_rfl) plugged
    (by kernel_rfl) given (by kernel_rfl) ((Invocation.matches_iff _ _ _).mpr (by kernel_rfl))
    (.inr (by rw [job_]; kernel_rfl))

noncomputable def inputs : List SystemLink.Input := [.object a,.object b]
-- Rewrite the reader while the filename and bytes are still variables.
private theorem edited {name : String} {bytes : ByteArray} {x : SystemLink.ObjectFile}
    (read : SystemLink.ObjectFile.read name bytes = .ok x) :
    SystemLink.Finish.edit j1.finish o1 name false bytes =
      .ok {SystemLink.Finish.slim j1.finish (SystemLink.Finish.bound j1.finish
        (SystemLink.Resolved.plain o1 x)) with withheld := false} := by
  unfold SystemLink.Finish.edit
  rw [show j1.finish.wrap.isEmpty = true from by kernel_rfl,show j1.finish.exports = none from by kernel_rfl]
  simp only [ite_true,Option.isNone_none]
  change (_ <$> _ <$> _ <$> _ <$> SystemLink.ObjectFile.read name bytes) = _
  rw [read]; rfl

theorem edit_a : SystemLink.Finish.edit j1.finish o1 "a.o" false first = .ok a := by
  rw [edited read_a]; kernel_rfl
theorem edit_b : SystemLink.Finish.edit j1.finish o1 "b.o" false second = .ok b := by
  rw [edited read_b]; kernel_rfl
noncomputable def flag (i : Nat) : ScriptSource.Flags := (((ScriptSource.filesOf src.files)[i]?).map Prod.snd).getD {}
theorem named : src.files = [.file "a.o" (flag 0),.file "b.o" (flag 1)] := by kernel_rfl
theorem disk_a : go (Disk.read "a.o") files = .ok first := by rw [go_is]; kernel_rfl
theorem disk_b : go (Disk.read "b.o") files = .ok second := by rw [go_is]; kernel_rfl
theorem comp_a : go (Command.compiled "a.o" first) files = .ok () := by rw [go_is]; kernel_rfl
theorem comp_b : go (Command.compiled "b.o" second) files = .ok () := by rw [go_is]; kernel_rfl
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

end LinkReference.Equivalence.DriverDuplicateRegular
