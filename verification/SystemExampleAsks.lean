import SystemExampleSettled

/-! The claim about links with the system stages is about this command (`asks`). -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
/-- The program that the command asks for. -/
noncomputable def program : SystemLink.Meaning.Selection := ⟨fate.options,fate.link,atoms.toArray,.ofList (System.named inputs fate.link)⟩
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
abbrev words : List String := args
theorem words_ : (Command.expand .gnu 16 args : Snapshot _).run files = .ok words := by kernel_rfl
theorem leveled : levels words := by
  have no : words.all (fun w => !w.startsWith "-O") = true := by decide_cbv
  exact fun w hw o => absurd o (by have := List.all_eq_true.mp no w hw; simpa using this)
theorem plugged : plugins words := by
  have no : words.all (fun w => !(w.startsWith "-plugin-opt" || w.startsWith "--plugin-opt")) = true := by decide_cbv
  intro w hw o
  have := List.all_eq_true.mp no w hw
  rcases o with o | o <;> simp [o] at this
noncomputable def stateOf : Command.State := match parsed with | .ok s => s | .error _ => {job := {inputs := [],output := ""}}
theorem interprets : (Command.interpret args : Snapshot _).run files = .ok stateOf := by kernel_rfl
theorem job_ : stateOf.job = j1 := by kernel_rfl
theorem given : ∀ o ∈ stateOf.job.given, o ∉ unshared := by
  have none_ : stateOf.job.given.all (fun o => !unshared.contains o) = true := by decide +kernel
  intro o mem no
  have := List.all_eq_true.mp none_ o mem
  simp [no] at this
theorem hands : Hands files args j1 := by
  have h : Hands files args stateOf.job := .intro words_ leveled plugged interprets given (by kernel_rfl) (by rw [show stateOf.job.options.flavor = some .gnu from by kernel_rfl]; decide)
    (.inl (by rw [show stateOf.job.kind = .staticPie from by kernel_rfl]; decide))
  rwa [job_] at h
/-- The claim about links with the system stages is about this command. -/
theorem asks : AsksSystem files args program :=
  .intro hands ((go_is _ _).symm.trans opens) ((go_is _ _).symm.trans programs) covers within
end SystemExample
