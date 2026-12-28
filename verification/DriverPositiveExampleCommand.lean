import DriverRouteEvidenceCommand
import DriverPositiveExampleInput

/-! Open and settle the PC32 pair under the original fixed-address job.
The file reads and all selection-dependent checks need fresh evidence. -/
namespace LinkReference.Equivalence.DriverPositiveExample.PC
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open LinkShared (second)
open LinkShared.Run (two two_is literal)
open DriverRouteEvidence.Witness (args stateOf j1 job_ given plugged words src o1)
open SystemExample (plain obj b read_b)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

noncomputable def inputs : List SystemLink.Input := [.object a,.object b]
theorem sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
theorem target : go (System.target src) files = .ok .x86 := by rw [go_is]; kernel_rfl
theorem setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by rw [go_is]; kernel_rfl
theorem disk_a : go (Disk.read "a.o") files = .ok first := by rw [go_is]; kernel_rfl
theorem disk_b : go (Disk.read "b.o") files = .ok second := by rw [go_is]; kernel_rfl
theorem comp_a : go (Command.compiled "a.o" first) files = .ok () := by rw [go_is]; kernel_rfl
theorem comp_b : go (Command.compiled "b.o" second) files = .ok () := by rw [go_is]; kernel_rfl
theorem elf_a : SystemLink.isElf first = true := by decide +kernel
theorem elf_b : SystemLink.isElf second = true := by decide +kernel
theorem kind_a : ((Relr.Elf.Format.of first).number first 16 2 == 3) = false := by decide +kernel
theorem kind_b : ((Relr.Elf.Format.of second).number second 16 2 == 3) = false := by decide +kernel
-- Reduce the option checks with abstract bytes so conversion cannot run
-- the object reader again while exposing the map over its result.
private theorem edit_read (name : String) (bytes : ByteArray) (x : SystemLink.ObjectFile)
    (read : SystemLink.ObjectFile.read name bytes = .ok x)
    (same : {SystemLink.Finish.slim j1.finish (SystemLink.Finish.bound j1.finish
      (SystemLink.Resolved.plain o1 x)) with withheld := false} = x) :
    SystemLink.Finish.edit j1.finish o1 name false bytes = .ok x := by
  unfold SystemLink.Finish.edit
  rw [show j1.finish.wrap.isEmpty = true from by kernel_rfl,show j1.finish.exports = none from by kernel_rfl]
  simp only [ite_true,Option.isNone_none]
  change (_ <$> _ <$> _ <$> _ <$> SystemLink.ObjectFile.read name bytes) = _
  rw [read]
  exact congrArg Except.ok same

theorem edit_a : SystemLink.Finish.edit j1.finish o1 "a.o" false first = .ok a :=
  edit_read _ _ _ read_a (by kernel_rfl)
theorem edit_b : SystemLink.Finish.edit j1.finish o1 "b.o" false second = .ok b :=
  edit_read _ _ _ read_b (by kernel_rfl)
noncomputable def flag (i : Nat) : ScriptSource.Flags := (((ScriptSource.filesOf src.files)[i]?).map Prod.snd).getD {}
theorem named : src.files = [.file "a.o" (flag 0),.file "b.o" (flag 1)] := by kernel_rfl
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

theorem informs : System.informed j1 o1 inputs = .ok o1 := by
  unfold System.informed
  have d : (o1.lazy || j1.stacked) = true := by kernel_rfl
  have l : j1.finish.loadedOnly = false := by kernel_rfl
  simp only [d,l,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
  kernel_rfl
evaluated supp : List SystemLink.Input := SystemLink.supplied o1 inputs
evaluated settled : ResultOf (SystemLink.Fate × Std.HashMap String Nat) := SystemLink.settleNames o1 inputs
noncomputable def fateOf : ResultOf (SystemLink.Fate × Std.HashMap String Nat) → SystemLink.Fate | .ok x => x.1 | .error _ => ⟨o1,SystemLink.Linkage.make default,none⟩
noncomputable def indexOf : ResultOf (SystemLink.Fate × Std.HashMap String Nat) → Std.HashMap String Nat | .ok x => x.2 | .error _ => {}
evaluated fate : SystemLink.Fate := fateOf settled
evaluated index : Std.HashMap String Nat := indexOf settled
theorem settles : SystemLink.settleNames o1 inputs = .ok (fate,index) := by rw [settled_is,← fate_is,← index_is]; rfl
evaluated trimmed : ResultOf (SystemLink.Fate × List SystemLink.Atom) := SystemLink.trim inputs fate index
noncomputable def atomsOf : ResultOf (SystemLink.Fate × List SystemLink.Atom) → List SystemLink.Atom | .ok x => x.2 | .error _ => []
evaluated atoms : List SystemLink.Atom := atomsOf trimmed
theorem trims : SystemLink.trim inputs fate index = .ok (fate,atoms) := by rw [trimmed_is,← atoms_is]; rfl

/-- The program that the command asks for. -/
noncomputable def program : SystemLink.Meaning.Selection := ⟨fate.options,fate.link,atoms.toArray,.ofList (System.named inputs fate.link),[]⟩
theorem programs : go (System.program j1) files = .ok program := by
  unfold System.program
  simp only [go_bind,opens,ok_bind,go_lift,informs]
  change (SystemLink.settleNames o1 inputs).bind _ = _
  rw [settles]
  change (SystemLink.trim inputs fate index).bind _ = _
  rw [trims]; rfl
evaluated agreed : Bool := SystemLink.Meaning.Covers o1
theorem covers : SystemLink.Meaning.Covers program.options = true := by
  rw [show program.options = o1 from by kernel_rfl,agreed_is]; rfl
reach definitions from LinkReferenceSystemLimits in LinkReference.System
evaluated chosen : List SystemLink.ObjectFile := fate.link.source.files.toList
evaluated open_ : List SystemLink.Global := fate.link.source.globals.toList.filter fun g => g.strong && g.owner == .undefined
evaluated defs : List (String × Nat) := chosen.flatMap definitions
evaluated weak : List (String × Nat) := defs.filter (·.2 == 0)
theorem within : System.beyond inputs program = none := by
  have p : System.passed inputs program = false := by
    unfold System.passed
    rw [show program.link.source.globals.toList.filter (fun g => g.strong && g.owner == .undefined) = [] from open__is]
    simp
  have q : System.overtaken program = false := by
    have d : program.link.source.files.toList.flatMap definitions = defs := by
      rw [show program.link.source.files.toList = chosen from chosen_is,defs_is]
    unfold System.overtaken
    rw [d]; simp only [weak_is]; unfold weak; simp
  have r : System.excluded program = false := by
    unfold System.excluded
    rw [← Array.any_toList,show program.link.source.files.toList = chosen from chosen_is]
    decide_cbv
  unfold System.beyond
  rw [p,q,r]; rfl
end LinkReference.Equivalence.DriverPositiveExample.PC
