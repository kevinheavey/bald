import DriverAliasPair
import DriverGnuDomainExamples
import SystemExampleReadSecond

/-! Repeat the positive example's provider on the original snapshot.
Only the two b.o arguments are opened. -/
namespace LinkReference.Equivalence.DriverAliasPair.Example
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open DriverGnuDomain DriverDomainOpen
open DriverPositiveExample.PC (files)
open SystemExample (b read_b)
open LinkShared (second)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def args := argv true ["b.o","b.o"]

theorem direct : Direct files "b.o" :=
  directOfDomain (strip := true) (paths := ["a.o","b.o"]) pc _ (by simp)

theorem member : Domain files args :=
  ⟨true,["b.o","b.o"],rfl,by decide,by decide,directPair direct {} {}⟩

open SystemExample (jobOf st opt)
computed parsed : ResultOf Command.State := (inv.interpret args : Snapshot _).run files
computed j1 : Command.Job := jobOf parsed
-- Check both occurrences in one read, without rerunning it for each state field.
noncomputable abbrev src : ScriptSource.State :=
  { dirs := ["/usr/local/lib/x86_64-linux-gnu", "/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu",
      "/usr/lib/x86_64-linux-gnu64", "/usr/local/lib64", "/lib64", "/usr/lib64", "/usr/local/lib",
      "/lib", "/usr/lib", "/usr/x86_64-linux-gnu/lib64", "/usr/x86_64-linux-gnu/lib"]
    inputs := #[.file "b.o" {static := true}, .file "b.o" {static := true}] }
theorem sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
theorem src_is : st ((j1.read : Snapshot _).run files) = src := by
  rw [← go_is,sources]; rfl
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

noncomputable def inputs : List SystemLink.Input := [.object b,.object b]
noncomputable def reader : System.Reader := ⟨j1.finish,o1⟩

theorem edit_b : SystemLink.Finish.edit j1.finish o1 "b.o" false second = .ok b := by
  -- Abstract the bytes so that change cannot evaluate the decoder before the rewrite.
  suffices ∀ bytes, SystemLink.ObjectFile.read "b.o" bytes = .ok b →
      SystemLink.Finish.edit j1.finish o1 "b.o" false bytes = .ok b from this second read_b
  intro bytes read
  unfold SystemLink.Finish.edit
  rw [show j1.finish.wrap.isEmpty = true from by kernel_rfl,show j1.finish.exports = none from by kernel_rfl]
  simp only [ite_true,Option.isNone_none]
  change (_ <$> _ <$> _ <$> _ <$> SystemLink.ObjectFile.read "b.o" bytes) = _
  rw [read]; kernel_rfl
noncomputable def flag (i : Nat) : ScriptSource.Flags := (((ScriptSource.filesOf src.files)[i]?).map Prod.snd).getD {}

theorem named : src.files = arguments [("b.o",flag 0),("b.o",flag 1)] := by kernel_rfl

theorem occurrences :
    (System.openInputs reader src.files : Snapshot _).run files = .ok inputs ∧
    files.read "b.o" = some b.bytes ∧
    SystemLink.Stages.Chosen.numbered ([b,b].map (·.path)) = [("b.o",0),("b.o",1)] := by
  have full : Full reader := by constructor <;> kernel_rfl
  have edited : edit files reader "b.o" = .ok b := edit_b
  obtain ⟨ok,_,read,_,ids⟩ := opened full direct (flag 0) (flag 1) edited
  rw [named]
  exact ⟨ok,read,ids⟩

theorem opens : go (System.opened j1) files = .ok (src,o1,inputs) := by
  have reads : go (System.openInputs ⟨j1.finish,o1⟩ src.files) files = .ok inputs := by
    rw [go_is]
    exact occurrences.1
  have gather : go (System.gathered j1 src o1) files = .ok inputs := by
    unfold System.gathered
    rw [show (o1.lazy && !j1.finish.wrap.isEmpty) = false from by kernel_rfl, ite_eq_right (by decide)]
    simp only [go_bind,reads,ok_bind]
    rw [go_is]; kernel_rfl
  unfold System.opened
  simp only [go_bind,sources,ok_bind,target,setting,gather]
  simp only [go_is]
  kernel_rfl

attribute [cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity
  Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity

evaluated agreed : Bool := SystemLink.Meaning.Covers o1
theorem static_exec : o1.kind = .exec ∧ o1.alone = true := by constructor <;> kernel_rfl

evaluated chosen : CoreLink.Result SystemLink.Choosing :=
  SystemLink.Request.choose {SystemLink.request o1 with multiple := true} (SystemLink.supplied o1 inputs)
noncomputable def choiceOf : CoreLink.Result SystemLink.Choosing → SystemLink.Choosing
  | .ok c => c
  | .error _ => {}
evaluated choice : SystemLink.Choosing := choiceOf chosen
theorem permissive : SystemLink.Request.choose {SystemLink.request o1 with multiple := true}
    (SystemLink.supplied o1 inputs) = .ok choice := by rw [chosen_is,← choice_is]; rfl

evaluated selected : List SystemLink.ObjectFile := choice.files.toList
evaluated dropped : List (Std.HashSet Nat) := choice.dropped.toList
evaluated offers : List (Offer SystemLink.Claim) := (b.summary {}).offers.toList

theorem strong : (⟨"f",1,.regular false⟩ : Offer SystemLink.Claim) ∈ (b.summary {}).offers := by
  rw [← Array.mem_toList_iff,offers_is]
  exact List.mem_cons_self

/-- Number the rows actually retained by the permissive chooser. A
path-only report that reuses ordinal zero for f's second owner is wrong. -/
theorem selectedIds :
    SystemLink.Stages.Chosen.numbered (choice.files.toList.map (·.path)) =
      [("b.o",0),("b.o",1)] := by
  rw [show choice.files.toList = [b,b] from by rw [selected_is]; rfl]
  exact occurrences.2.2

theorem noCollapse :
    SystemLink.Stages.Chosen.numbered (choice.files.toList.map (·.path)) ≠
      [("b.o",0),("b.o",0)] := by
  rw [selectedIds]
  decide

theorem duplicate : choice.Twice :=
  twice (f := b) (by rw [selected_is]; rfl) (by rw [dropped_is]; rfl) strong

theorem clashes : ClashesFor inv files args :=
  .twice hands ((go_is _ _).symm.trans opens) (by rw [agreed_is]; rfl)
    (by kernel_rfl) (by kernel_rfl) permissive duplicate.clash

def diagnostic := "b.o: multiple definition of `f', first defined in b.o"

evaluated strictResult : CoreLink.Result SystemLink.Choosing :=
  (SystemLink.request o1).choose (SystemLink.supplied o1 inputs)

/-- The original request stops at choose, with the same path in both diagnostic positions. -/
theorem strict : (SystemLink.request o1).choose (SystemLink.supplied o1 inputs) =
    .error diagnostic := by rw [strictResult_is]; rfl

-- The two definitions are not the same number.
evaluated tolerated : Bool := (SystemLink.request o1).harmless (SystemLink.supplied o1 inputs)

theorem settles : SystemLink.settleNames o1 inputs = .error diagnostic := by
  have gnu : o1.lazy = false := by kernel_rfl
  unfold SystemLink.settleNames
  rw [SystemLink.resolve_refuses (e := diagnostic) ?_ (by rw [gnu,ite_eq_right (by decide),tolerated_is]; rfl)]; rfl
  unfold SystemLink.attempt SystemLink.Resolved.run
  rw [gnu,ite_eq_right (by decide),strict]; rfl

theorem informs : System.informed j1 o1 inputs = .ok o1 := by
  unfold System.informed
  have d : (o1.lazy || j1.stacked) = true := by kernel_rfl
  have l : j1.finish.loadedOnly = false := by kernel_rfl
  simp only [d,l,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
  kernel_rfl

theorem program_error : (System.program j1 : Snapshot _).run files = .error diagnostic := by
  rw [← go_is]
  unfold System.program
  simp only [go_bind,opens,ok_bind,go_lift,informs]
  change (SystemLink.settleNames o1 inputs).bind _ = _
  rw [settles]; rfl

theorem no_program (p : SystemLink.Meaning.Selection) : ¬ AsksSystemFor inv files args p := by
  rintro ⟨other,_,made,_,_⟩
  have mine := hands
  generalize same : j1 = j at mine
  obtain ⟨_,_,one,_,_,_,_⟩ := mine
  obtain ⟨_,_,two,_,_,_,_⟩ := other
  cases one.symm.trans two
  rw [← same,program_error] at made
  cases made

theorem refused : referenceFor inv files args = none := reference_clashes_for clashes

evaluated single : CoreLink.Result SystemLink.Choosing :=
  (SystemLink.request o1).choose (SystemLink.supplied o1 [.object b])

/-- Removing just one occurrence lets the original strict chooser succeed. -/
theorem singleAccepted : ∃ c, (SystemLink.request o1).choose
    (SystemLink.supplied o1 [.object b]) = .ok c := by
  rw [single_is]
  exact ⟨_,rfl⟩

theorem required {bald} (eqv : SystemEquivalentIfFor inv Domain bald) :
    bald files args = none := eqv.refuses _ _ member clashes

/-- The remaining production contracts concern raw selection, individual
decodes and strict ownership. The two raw handles need not be identical. -/
theorem driver {t : Between} (c : LinkRoutes.Calls t.types)
    (payload : t.Raw → String × ByteArray) (observe : t.Object → SystemLink.ObjectFile)
    (owner : t.Binding → String → Option ((String × Nat) × Nat))
    (selects : ∀ rs, LinkRoutes.Ideal.raw c files args = some rs →
      rs.map payload = [("b.o",second),("b.o",second)])
    (parses : ∀ u obj, payload u = ("b.o",second) → c.parse u = some obj →
      SystemLink.ObjectFile.read "b.o" second = .ok (observe obj))
    (binds : ∀ us binding, LinkRoutes.Ideal.objects c files args = some us →
      LinkRoutes.Ideal.binding c files args = some binding → Owns (us.map observe) (owner binding)) :
    (driven c).link files args = none := by
  have same : (b.path,b.bytes) = ("b.o",second) := by
    change ("b.o",LinkShared.Run.two) = _
    rw [LinkShared.Run.two_is]
  refine drivenRefused c observe owner strong payload ?_ ?_ binds
  · rw [same]
    exact selects
  · rw [same]
    intro u obj raw ok
    exact Except.ok.inj ((parses u obj raw ok).symm.trans read_b)

#print axioms driver
#print axioms noCollapse
#print axioms occurrences
#print axioms required
#print axioms refused
#print axioms program_error
#print axioms no_program
#print axioms singleAccepted
end LinkReference.Equivalence.DriverAliasPair.Example
