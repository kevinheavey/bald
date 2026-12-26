import SystemImportOpened

/-! Inputs that contradict each other, for which the claim says that Bald refuses the link: here a use of a name that nothing defines, with `-z defs`. The object is that
of [SystemImportFiles](SystemImportFiles.lean), without its library. -/
namespace SystemClashMissing
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
def files : CoreLink.Files where
  read p := if p = "m.o" then some SystemImport.caller else none
def args : List String := ["-shared","-z","defs","-z","noexecstack","-o","out","m.o"]
computed parsed : ResultOf Command.State := (Command.interpret args : Snapshot _).run files
computed j1 : Command.Job := SystemImport.jobOf parsed
-- Reuse the search directories from the import example. Check the entire read
-- once, without recomputing it for each field of the source state.
noncomputable abbrev src : ScriptSource.State := { dirs := SystemImport.src.dirs, inputs := #[.file "m.o" {}] }
theorem sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
theorem src_is : SystemImport.st ((j1.read : Snapshot _).run files) = src := by
  rw [← go_is, sources]; rfl
theorem target : go (System.target src) files = .ok .x86 := by rw [go_is]; kernel_rfl
computed o1 : SystemLink.Options := SystemImport.opt ((System.settings (System.yielding j1) .x86 none : Snapshot _).run files)
theorem setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by rw [go_is]; kernel_rfl
noncomputable def inputs : List SystemLink.Input := [.object SystemImport.object]
noncomputable def flag : ScriptSource.Flags := (((ScriptSource.filesOf src.files)[0]?).map Prod.snd).getD {}
theorem named : src.files = [.file "m.o" flag] := by kernel_rfl
theorem disk : go (Disk.read "m.o") files = .ok SystemImport.caller := by rw [go_is]; kernel_rfl
theorem plain_ : go (Command.compiled "m.o" SystemImport.caller) files = .ok () := by
  refine Eq.trans ?_ SystemImport.compiled_object
  unfold Command.compiled
  split <;> rw [go_is, go_is] <;> rfl
theorem edits : SystemLink.Finish.edit j1.finish o1 "m.o" false SystemImport.caller = .ok SystemImport.object :=
  SystemImport.unchanged (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) SystemImport.reads_object_ (by cbv) (by cbv)
theorem opens_file : go (System.openInput ⟨j1.finish,o1⟩ (.file "m.o" flag)) files = .ok (.object SystemImport.object) := by
  unfold System.openInput System.Reader.object
  simp only [go_bind,disk,ok_bind,plain_,SystemImport.elf_object,SystemImport.kind_object,go_lift,edits,go_pure,ite_true,Bool.false_eq_true,ite_false]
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
attribute [cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity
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
    have k : (program.options.kind != .shared) = false := by kernel_rfl
    unfold System.passed
    simp only [k,Bool.false_and]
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
abbrev words : List String := args
theorem words_ : (Command.expand .gnu 16 args : Snapshot _).run files = .ok words := by kernel_rfl
theorem plugged : plugins words := by
  have no : words.all (fun w => !(w.startsWith "-plugin-opt" || w.startsWith "--plugin-opt")) = true := by decide_cbv
  intro w hw o
  have := List.all_eq_true.mp no w hw
  rcases o with o | o <;> simp [o] at this
noncomputable def stateOf : Command.State := match parsed with | .ok s => s | .error _ => {job := {inputs := [],output := ""}}
theorem interprets : (Command.interpret args : Snapshot _).run files = .ok stateOf := by rw [parsed_is]; rfl
theorem job_ : stateOf.job = j1 := by kernel_rfl
theorem given : ∀ o ∈ stateOf.job.given, o ∉ unshared := by
  have none_ : stateOf.job.given.all (fun o => !unshared.contains o) = true := by decide +kernel
  intro o mem no
  have := List.all_eq_true.mp none_ o mem
  simp [no] at this
theorem hands : Hands files args j1 := by
  have h : Hands files args stateOf.job := .intro words_ plugged interprets given (by kernel_rfl) (by change stateOf.job.options.flavor ≠ some .lld; rw [show stateOf.job.options.flavor = some .gnu from by kernel_rfl]; decide)
    (.inl (by rw [show stateOf.job.kind = .shared from by kernel_rfl]; decide))
  rwa [job_] at h
/-- The claim about links with the system stages is about this command. -/
theorem asks : AsksSystem files args program :=
  .intro hands ((go_is _ _).symm.trans opens) ((go_is _ _).symm.trans programs) covers within
evaluated chosen_atoms : List SystemLink.Atom := atoms.toArray.toList
-- The code of `m.o`, and its call of `f`.
evaluated code : SystemLink.Atom := chosen_atoms[0]!
evaluated call : SystemLink.Reloc := code.data.relocs[0]!
evaluated marked : Bool := fate.options.machine.marker call.code
evaluated lost : Bool := ({options := fate.options, link := fate.link, atoms := atoms.toArray} : SystemLink.Plan).lacks (fate.link.key code.file call.symbol)
theorem clashes : Clashes files args := by
  refine .missing (a := code) (r := call) asks ?_ ?_ ?_ ?_
  · rw [← Array.mem_toList_iff,show program.atoms.toList = chosen_atoms from chosen_atoms_is]
    exact List.mem_cons_self
  · rw [← Array.mem_toList_iff]
    exact List.mem_cons_self
  · exact marked_is
  · exact lost_is
/-- So the Lean linker refuses it. -/
theorem refused : reference files args = none := reference_clashes clashes
end SystemClashMissing
