import SystemLazyExampleSettled
import LinkReferenceSystemEquivalence

/-! The claim about whole links speaks about this link in LLD mode (`asks`): the driver is `bald` without any selector. -/
namespace SystemLazy
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkArchive LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
attribute [local cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity

/-- LLD's search loads the member although the archive stands before the object that needs it. -/
theorem loaded : fate.link.source.files.toList.map (·.path) = ["c.o","lib.a(f.o)"] := by decide_cbv
evaluated eager : ResultOf SystemLink.Choosing := SystemLink.Request.choose (SystemLink.request {o1 with lazy := false}) inputs
/-- GNU ld's search of the same inputs passes over it. -/
theorem passed_over : eager.toOption.map (·.files.toList.map (·.path)) = some ["c.o"] := by decide_cbv

/-- The program that the command asks for. -/
noncomputable def program : SystemLink.Meaning.Selection := ⟨fate.options,fate.link,atoms.toArray,.ofList (System.named inputs fate.link),[]⟩
theorem programs : go (System.program j1) files = .ok program := by
  unfold System.program
  simp only [go_bind,opens,ok_bind,go_lift,informs]
  change (SystemLink.settleNames o1 inputs).bind _ = _
  rw [settles]
  change (SystemLink.trim inputs fate index).bind _ = _
  rw [trims]; rfl
evaluated agreed : Bool := SystemLink.Meaning.Covers fate.options
theorem covers : SystemLink.Meaning.Covers program.options = true := by
  rw [show program.options = fate.options from rfl,agreed_is]; rfl
reach unsupported from LinkReferenceSystem in LinkReference.System
reach definitions from LinkReferenceSystemLimits in LinkReference.System
evaluated chosen : List SystemLink.ObjectFile := fate.link.source.files.toList
evaluated open_ : List SystemLink.Global := fate.link.source.globals.toList.filter fun g => g.strong && g.owner == .undefined
evaluated defs : List (String × Nat) := chosen.flatMap definitions
evaluated weak : List (String × Nat) := defs.filter (·.2 == 0)
theorem near : System.passed inputs program = false := by
  unfold System.passed
  rw [show program.link.source.globals.toList.filter (fun g => g.strong && g.owner == .undefined) = [] from open__is]
  simp
theorem single : System.overtaken program = false := by
  have d : program.link.source.files.toList.flatMap definitions = defs := by
    rw [show program.link.source.files.toList = chosen from chosen_is,defs_is]
  unfold System.overtaken
  rw [d]; simp only [weak_is]; unfold weak; simp
theorem included : System.excluded program = false := by
  unfold System.excluded
  rw [← Array.any_toList,show program.link.source.files.toList = chosen from chosen_is]
  decide_cbv
theorem unspelled : System.spelled program = false := by
  unfold System.spelled
  rw [show program.options = fate.options from rfl]
  decide_cbv
-- The program has one relocation, a call.
evaluated codes : List Nat := atoms.flatMap fun a => a.data.relocs.toList.map (·.code)
theorem undivided : System.divided program = false := by
  unfold System.divided
  have none_ : ∀ (xs : List (SystemLink.Key × Nat)), (∀ x ∈ xs, x.2 ≠ 1) → ∀ s : Std.HashSet SystemLink.Key, (xs.any fun u => u.2 == 1 && s.contains u.1) = false := by
    intro xs h s
    rw [List.any_eq_false]
    intro x mem yes
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    exact h x mem yes.1
  rw [none_,Bool.and_false]
  intro x mem
  obtain ⟨a,here,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,there,mem⟩ := List.mem_filterMap.mp mem
  have code : x.2 = r.code := by
    simp only [Option.ite_none_right_eq_some,Option.some.injEq] at mem
    exact mem.2 ▸ rfl
  have : r.code ∈ codes := by
    rw [← codes_is]
    exact List.mem_flatMap.mpr ⟨a,by simpa [program] using here,List.mem_map.mpr ⟨r,there,rfl⟩⟩
  have all : ∀ n ∈ codes, n ≠ 1 := by unfold codes; decide
  rw [code]; exact all _ this
theorem within : System.beyond inputs program = none := by
  unfold System.beyond
  rw [near,single,included,unspelled,undivided]; rfl

theorem words_ : (inv.expand args : Snapshot _).run files = .ok args := by kernel_rfl
theorem plugged : plugins args := by
  have no : args.all (fun w => !(w.startsWith "-plugin-opt" || w.startsWith "--plugin-opt")) = true := by decide_cbv
  intro w hw o
  have := List.all_eq_true.mp no w hw
  rcases o with o | o <;> simp [o] at this
noncomputable def stateOf : Command.State := match parsed with | .ok s => s | .error _ => {job := {inputs := [],output := ""}}
theorem interprets : (inv.interpret args : Snapshot _).run files = .ok stateOf := by rw [parsed_is]; rfl
theorem job_ : stateOf.job = j1 := by kernel_rfl
theorem given : ∀ o ∈ stateOf.job.given, o ∉ unshared := by
  have none_ : stateOf.job.given.all (fun o => !unshared.contains o) = true := by decide +kernel
  intro o mem no
  have := List.all_eq_true.mp none_ o mem
  simp [no] at this
theorem takes : go (System.takes j1) files = .ok true := by
  unfold System.takes
  have a : (!j1.finish.relocatable && (j1.refuse unsupported).toOption.isSome) = true := by kernel_rfl
  simp only [a,ite_true,go_bind,sources,ok_bind,Option.isNone_none,target,Bool.true_and,go_pure,show (SystemLink.Machine.x86 == SystemLink.Machine.x86) = true from rfl]
theorem hands : HandsFor inv files args j1 := by
  have h : HandsFor inv files args stateOf.job := .intro words_ plugged interprets given (by kernel_rfl) (by show inv.agrees args stateOf.job = true; kernel_rfl)
    (.inr (by rw [job_,← go_is]; exact takes))
  rwa [job_] at h
theorem asks : AsksSystemFor inv files args program :=
  .intro hands ((go_is _ _).symm.trans opens) ((go_is _ _).symm.trans programs) covers within

/-- So a linker that meets the claim in this mode has to link the command, if the Lean linker does and no exception applies. -/
theorem owed {bald : Linker} (h : EquivalenceFor inv bald) (links : (referenceFor inv files args).isSome) (strict : ¬Excused program) :
    ∃ b, bald files args = some b ∧ Shows program b := by
  obtain ⟨b,made⟩ := Option.isSome_iff_exists.mp ((h.accepts files args program trivial asks links).resolve_right strict)
  obtain ⟨a,own⟩ := Option.isSome_iff_exists.mp links
  exact ⟨b,made,(h.agrees files args program a b trivial asks own made).2⟩
#print axioms asks
end SystemLazy
