import SystemImportOpened
import JoinWitness

/-! Inputs that contradict each other: the same object twice, so that two files define the same names. The object is that of
[SystemImportFiles](SystemImportFiles.lean). -/
namespace SystemClashTwice
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
def files : CoreLink.Files where
  read p := if p = "m.o" then some SystemImport.caller else none
def args : List String := ["-shared","-z","noexecstack","-o","out","m.o","m.o"]
computed parsed : ResultOf Command.State := (Command.interpret args : Snapshot _).run files
computed j1 : Command.Job := SystemImport.jobOf parsed
-- Reuse the search directories from the import example. Check the entire read
-- once, without recomputing it for each field of the source state.
noncomputable abbrev src : ScriptSource.State := { dirs := SystemImport.src.dirs, inputs := #[.file "m.o" {}, .file "m.o" {}] }
theorem sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
theorem src_is : SystemImport.st ((j1.read : Snapshot _).run files) = src := by
  rw [← go_is, sources]; rfl
theorem target : go (System.target src) files = .ok .x86 := by rw [go_is]; kernel_rfl
computed o1 : SystemLink.Options := SystemImport.opt ((System.settings (System.yielding j1) .x86 none : Snapshot _).run files)
theorem setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by rw [go_is]; kernel_rfl
noncomputable def inputs : List SystemLink.Input := [.object SystemImport.object,.object SystemImport.object]
noncomputable def flag : ScriptSource.Flags := (((ScriptSource.filesOf src.files)[0]?).map Prod.snd).getD {}
theorem named : src.files = [.file "m.o" flag,.file "m.o" flag] := by kernel_rfl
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
  unfold System.openInputs System.openInputs System.openInputs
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
attribute [cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity
evaluated agreed : Bool := SystemLink.Meaning.Covers o1
evaluated supp : List SystemLink.Input := SystemLink.supplied o1 inputs
-- The files that a link with `--allow-multiple-definition` would choose.
evaluated chosen : ResultOf SystemLink.Choosing := SystemLink.Request.choose {SystemLink.request o1 with multiple := true} (SystemLink.supplied o1 inputs)
noncomputable def choiceOf : ResultOf SystemLink.Choosing → SystemLink.Choosing | .ok c => c | .error _ => {}
evaluated choice : SystemLink.Choosing := choiceOf chosen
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
theorem c_ : SystemLink.Request.choose {SystemLink.request o1 with multiple := true} (SystemLink.supplied o1 inputs) = .ok choice := by rw [chosen_is,← choice_is]; rfl
evaluated files_ : List SystemLink.ObjectFile := choice.files.toList
evaluated dropped_ : List (Std.HashSet Nat) := choice.dropped.toList
evaluated file : SystemLink.ObjectFile := files_[0]!
evaluated lost : Std.HashSet Nat := dropped_[0]!
evaluated offers : List (Offer SystemLink.Claim) := (file.summary lost).offers.toList
theorem defines : (⟨"_start",1,.regular false⟩ : Offer SystemLink.Claim) ∈ (file.summary lost).offers := by
  rw [← Array.mem_toList_iff,offers_is]; exact List.mem_cons_self
theorem clashes : Clashes files args := by
  refine .twice hands ((go_is _ _).symm.trans opens) (by rw [agreed_is]; rfl) (by kernel_rfl) (by kernel_rfl) c_
    (SystemLink.Choosing.Twice.clash ⟨"_start",0,1,1,1,file,file,lost,lost,.inl (by decide),?_,?_,?_,?_,defines,defines⟩)
  · rw [← Array.getElem?_toList,files__is]; rfl
  · rw [← Array.getElem?_toList,dropped__is]; rfl
  · rw [← Array.getElem?_toList,files__is]; rfl
  · rw [← Array.getElem?_toList,dropped__is]; rfl
/-- So the Lean linker refuses it. -/
theorem refused : reference files args = none := reference_clashes clashes
theorem informs : System.informed j1 o1 inputs = .ok o1 := by
  unfold System.informed
  have d : (o1.lazy || j1.stacked) = true := by kernel_rfl
  have l : j1.finish.loadedOnly = false := by kernel_rfl
  simp only [d,l,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
  kernel_rfl
evaluated settled : ResultOf (SystemLink.Fate × Std.HashMap String Nat) := SystemLink.settleNames o1 inputs
noncomputable def failed : ResultOf (SystemLink.Fate × Std.HashMap String Nat) → Bool | .ok _ => false | .error _ => true
theorem fails : failed (SystemLink.settleNames o1 inputs) = true := by rw [settled_is]; rfl
/-- The command asks for no program. -/
theorem no_program {p : SystemLink.Meaning.Selection} : ¬AsksSystem files args p := by
  rintro ⟨other,_,made,_,_⟩
  have mine := hands
  generalize same : j1 = j at mine
  obtain ⟨_,_,one,_,_,_,_⟩ := mine
  obtain ⟨_,_,two,_,_,_,_⟩ := other
  cases one.symm.trans two
  rw [← same,← go_is] at made
  unfold System.program at made
  simp only [go_bind,opens,ok_bind,go_lift,informs] at made
  have bad := fails
  cases h : SystemLink.settleNames o1 inputs with
  | ok x => rw [h] at bad; cases bad
  | error e =>
    change (SystemLink.settleNames o1 inputs).bind _ = _ at made
    rw [h] at made; cases made
/-- What `join` says for this link and the pipeline of the Lean linker: it refuses it. -/
theorem joined : JoinWitness.own.link files args = none :=
  (join JoinWitness.correct).refuses files args (fun _ _ asks => absurd asks no_program) clashes
end SystemClashTwice
