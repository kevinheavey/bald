import DriverMissingStrongInputs

/-! Strict selection succeeds before the missing-symbol check. -/
namespace DriverMissingStrong.Pair
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
theorem informs : System.informed j1 o1 inputs = .ok o1 := by
  unfold System.informed
  have d : (o1.lazy || j1.stacked) = true := by kernel_rfl
  have l : j1.finish.loadedOnly = false := by kernel_rfl
  simp only [d,l,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
  kernel_rfl
attribute [local cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity

-- Compare literal section and option prefixes without building byte arrays.
private theorem prefixChars (s pat : String) :
    s.startsWith pat = pat.toList.isPrefixOf s.toList := by
  rw [Bool.eq_iff_iff,String.startsWith_string_iff,List.isPrefixOf_iff_prefix]
attribute [local cbv_eval] prefixChars

-- Avoid decoding each UTF-8 prefix again for unversioned names.
reach aux from CoreLinkSplit in CoreLink.Split
private theorem splitVersionChars (s : String) :
    s.splitOn "@" = if '@' ∈ s.toList then String.splitOnAux s "@" 0 0 0 [] else [s] := by
  rw [String.splitOn,ite_eq_right (by decide)]
  split
  · rfl
  · exact aux s "@" '@' rfl (by decide) (by assumption) 0
attribute [local cbv_eval] splitVersionChars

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
def inv : Invocation := .driver "ld.bfd"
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
  -- The driver selects GNU defaults. Reuse the checked parse, then discharge
  -- its additional flavor check on the resulting state.
  have sel : inv.select args = .ok (⟨.bfd,false⟩,args) := by kernel_rfl
  have style : (⟨.bfd,false⟩ : Invocation.Profile).style = .gnu := rfl
  have expand : go (Command.expand .gnu 16 args) files = .ok words := by rw [go_is]; kernel_rfl
  have expanded : (inv.expand args : Snapshot _).run files = .ok words := by
    rw [← go_is,Invocation.expand,go_bind,go_lift,sel,ok_bind]
    exact expand
  have driver : (inv.interpret args : Snapshot _).run files = .ok stateOf := by
    have parsedOk : go (Command.interpret args) files = .ok stateOf := by
      rw [go_is,parsed_is]; rfl
    rw [← go_is]
    unfold inv at sel ⊢
    simp only [Invocation.interpret,Command.interpret,go_bind,go_lift,sel,ok_bind,
      style,expand,Bool.false_and,Bool.false_eq_true,ite_false] at parsedOk ⊢
    generalize (Command.parse Command.defaults words >>= Command.State.finish) = result at parsedOk ⊢
    cases result with
    | error => cases parsedOk
    | ok s =>
      rw [ok_bind] at parsedOk ⊢
      cases e : go (Command.absent s.separate) files <;> rw [e] at parsedOk
      · cases parsedOk
      · rw [ok_bind,go_pure] at parsedOk
        cases Except.ok.inj parsedOk
        simp only [show stateOf.job.given.contains "--flavor" = false from by kernel_rfl,
          Bool.false_eq_true,ite_false,go_bind,e,ok_bind,go_pure]
  rw [← job_]
  exact .intro expanded plugged driver given (by kernel_rfl)
    ((Invocation.matches_iff _ _ _).mpr (by kernel_rfl))
    (.inl (by rw [show stateOf.job.kind = .shared from by kernel_rfl]; decide))

theorem asks : AsksSystemFor inv files args program :=
  .intro hands ((go_is _ _).symm.trans opens) ((go_is _ _).symm.trans programs) covers within
end DriverMissingStrong.Pair
