import DriverDataSplitInput
import DriverPositiveExampleValid

/-! The request and its live reference, independent of output success.
This concerns reference selection, without a claim about the Rust driver. -/
namespace LinkReference.Equivalence.DriverGnuDomain.DataSplit
open LinkReference
open LinkObjects LinkPlan CoreLink LinkEvaluate
open DriverPositiveExample.PC (fateOf indexOf atomsOf)
open DriverRouteEvidence.Witness (args j1 o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

theorem informs : System.informed j1 o1 inputs = .ok o1 := by
  unfold System.informed
  have d : (o1.lazy || j1.stacked) = true := by kernel_rfl
  have l : j1.finish.loadedOnly = false := by kernel_rfl
  simp only [d,l,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
  kernel_rfl
evaluated settled : ResultOf (SystemLink.Fate × Std.HashMap String Nat) := SystemLink.settleNames o1 inputs
evaluated fate : SystemLink.Fate := fateOf settled
evaluated index : Std.HashMap String Nat := indexOf settled
theorem settles : SystemLink.settleNames o1 inputs = .ok (fate,index) := by rw [settled_is,← fate_is,← index_is]; rfl
evaluated trimmed : ResultOf (SystemLink.Fate × List SystemLink.Atom) := SystemLink.trim inputs fate index
evaluated atoms : List SystemLink.Atom := atomsOf trimmed
theorem trims : SystemLink.trim inputs fate index = .ok (fate,atoms) := by rw [trimmed_is,← atoms_is]; rfl

/-- The program that the command asks for. -/
noncomputable def program : SystemLink.Meaning.Selection :=
  ⟨fate.options,fate.link,atoms.toArray,.ofList (System.named inputs fate.link),[]⟩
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

theorem asks : AsksSystemFor inv files args program :=
  .intro hands ((go_is _ _).symm.trans opens) ((go_is _ _).symm.trans programs) covers within

open DriverPositiveExample

theorem selected : program.link.source.files.toList.map (·.bytes) = [PC.one,two] := by
  kernel_rfl

-- None of these checks consults the direct-input set.
private noncomputable def direct_ : Std.HashSet Nat := .ofList (System.named inputs fate.link)
attribute [local cbv_opaque] direct_
private theorem program_is : program = ⟨fate.options,fate.link,atoms.toArray,direct_,[]⟩ := rfl

theorem unexcused : ¬ Excused program := by
  apply required
  · intro f m
    have h : f.bytes ∈ program.link.source.files.toList.map (·.bytes) :=
      List.mem_map.mpr ⟨f,by simpa using m,rfl⟩
    rw [selected] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    left
    rcases h with h | h
    · rw [h]; exact relocated
    · rw [h]; exact valid_sound (by decide_cbv)
  · rw [program_is]; decide_cbv
  · rw [program_is]; decide_cbv
  · rw [program_is]; decide_cbv
  · rw [program_is]; decide_cbv
  · kernel_rfl
  · kernel_rfl

/-- The sole surviving relocation starts in executable code. Its target
is the second object's initialized writable byte, distinct even from
the first object's writable byte. Atom indices differ from section indices. -/
def CrossFile (p : SystemLink.Meaning.Selection) : Prop :=
  p.atoms[0]? = some ⟨0,⟨1,".text",1,6,1,8,0,0,⟨#[72,141,5,0,0,0,0,195]⟩,
    #[⟨3,2,2,-4,none,none⟩]⟩⟩ ∧
  p.atoms[1]? = some ⟨0,⟨3,".data",1,3,1,1,0,0,⟨#[5]⟩,#[]⟩⟩ ∧
  p.atoms[4]? = some ⟨1,⟨2,".data",1,3,1,1,0,0,⟨#[6]⟩,#[]⟩⟩ ∧
  (p.atoms.toList.map (·.data.relocs.size)).sum = 1 ∧
  p.link.place (p.link.key 0 2) = .inside 1 2 0

theorem crossFile : CrossFile program := by
  unfold CrossFile
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

/-- With the original provider the identical use instead resolves to code. -/
theorem control : PC.program.link.place (PC.program.link.key 0 2) = .inside 1 1 0 ∧
    ¬ CrossFile PC.program := by
  have old : PC.program.link.place (PC.program.link.key 0 2) = .inside 1 1 0 := by kernel_rfl
  refine ⟨old,fun h => ?_⟩
  cases old.symm.trans h.2.2.2.2

theorem positive : Domain files args ∧ AsksSystemFor inv files args program ∧
    ¬ Excused program ∧ CrossFile program :=
  ⟨member,asks,unexcused,crossFile⟩

#print axioms positive
#print axioms control
end LinkReference.Equivalence.DriverGnuDomain.DataSplit
