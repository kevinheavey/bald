import DriverAuditRefusal
import DriverAuditRefusalOpen

/-! The weak definition remains in the selected files. Check the winning
symbol, both modes of choose and the separate missing-use alternative. -/
namespace LinkReference.Equivalence.DriverAuditRefusal.Weak
open LinkReference CoreLink LinkEvaluate
open DriverDuplicateRegular (args inv j1 o1 src Owns)
open SystemExample (b)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

attribute [cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity
  Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity

evaluated chosen : CoreLink.Result SystemLink.Choosing :=
  (SystemLink.request o1).choose (SystemLink.supplied o1 inputs)
evaluated choice : SystemLink.Choosing := DriverDuplicateRegular.choiceOf chosen

theorem strict : (SystemLink.request o1).choose (SystemLink.supplied o1 inputs) =
    .ok choice := by rw [chosen_is,← choice_is]; rfl

theorem permissive : SystemLink.Request.choose {SystemLink.request o1 with multiple := true}
    (SystemLink.supplied o1 inputs) = .ok choice.allowing :=
  SystemLink.Request.choose_allowing strict

evaluated selected : List SystemLink.ObjectFile := choice.files.toList
evaluated dropped : List (Std.HashSet Nat) := choice.dropped.toList
evaluated offers : List (Offer SystemLink.Claim) := (a.summary {}).offers.toList
evaluated winner : SystemLink.Owner × Bool := choice.owner "f"

theorem retained : choice.files.toList = [a,b] ∧ choice.dropped.toList = [{},{}] ∧
    (⟨"f",2,.regular true⟩ : Offer SystemLink.Claim) ∈ (a.summary {}).offers ∧
    (⟨"f",1,.regular false⟩ : Offer SystemLink.Claim) ∈ (b.summary {}).offers ∧
    choice.owner "f" = (.regular 1 1,false) := by
  rw [selected_is,dropped_is,← Array.mem_toList_iff,offers_is,winner_is]
  exact ⟨rfl,rfl,List.mem_cons_of_mem _ List.mem_cons_self,DriverDuplicateRegular.right,rfl⟩

theorem single : ¬ choice.allowing.Twice :=
  SystemLink.Request.choose_single (c := choice) strict (by kernel_rfl)
    (SystemLink.Request.assigned_none (SystemLink.request o1) (by kernel_rfl)) (by kernel_rfl)

theorem consistent : ∃ owner, Owns [(a.summary {}).offers,(b.summary {}).offers] owner := by
  have h := (owns_iff choice.allowing).mpr single
  unfold rows SystemLink.Choosing.allowing at h
  dsimp only at h
  rw [retained.1,retained.2.1] at h
  exact h

theorem informs : System.informed j1 o1 inputs = .ok o1 := by
  unfold System.informed
  have d : (o1.lazy || j1.stacked) = true := by kernel_rfl
  have l : j1.finish.loadedOnly = false := by kernel_rfl
  simp only [d,l,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
  kernel_rfl

evaluated settled : CoreLink.Result (SystemLink.Fate × Std.HashMap String Nat) := SystemLink.settleNames o1 inputs
noncomputable def fateOf : CoreLink.Result (SystemLink.Fate × Std.HashMap String Nat) → SystemLink.Fate | .ok x => x.1 | .error _ => ⟨o1,SystemLink.Linkage.make default,none⟩
noncomputable def indexOf : CoreLink.Result (SystemLink.Fate × Std.HashMap String Nat) → Std.HashMap String Nat | .ok x => x.2 | .error _ => {}
evaluated fate : SystemLink.Fate := fateOf settled
evaluated index : Std.HashMap String Nat := indexOf settled
theorem settles : SystemLink.settleNames o1 inputs = .ok (fate,index) := by rw [settled_is,← fate_is,← index_is]; rfl
evaluated trimmed : CoreLink.Result (SystemLink.Fate × List SystemLink.Atom) := SystemLink.trim inputs fate index
noncomputable def atomsOf : CoreLink.Result (SystemLink.Fate × List SystemLink.Atom) → List SystemLink.Atom | .ok x => x.2 | .error _ => []
evaluated atoms : List SystemLink.Atom := atomsOf trimmed
theorem trims : SystemLink.trim inputs fate index = .ok (fate,atoms) := by rw [trimmed_is,← atoms_is]; rfl
noncomputable def program : SystemLink.Meaning.Selection := ⟨fate.options,fate.link,atoms.toArray,.ofList (System.named inputs fate.link),[]⟩
theorem programs : go (System.program j1) files = .ok program := by
  unfold System.program
  simp only [go_bind,opened,ok_bind,go_lift,informs]
  change (SystemLink.settleNames o1 inputs).bind _ = _
  rw [settles]
  change (SystemLink.trim inputs fate index).bind _ = _
  rw [trims]; rfl

theorem noMissing : ¬ Missing inv files args := by
  rintro ⟨p,⟨other,_,made,_,_⟩,atom,mem,r,listed,_⟩
  cases sameJob hands other
  rw [← go_is,programs] at made
  cases made
  have empty : program.atoms.toList.all (fun x => x.data.relocs.isEmpty) = true := by
    kernel_rfl
  have h := List.all_eq_true.mp empty atom (Array.mem_toList_iff.mpr mem)
  rw [Array.isEmpty_iff.mp h] at listed
  simp at listed

theorem noClash : ¬ ClashesFor inv files args := by
  rw [strict_iff_missing (c := choice) hands ((go_is _ _).symm.trans opened)
    (by rw [DriverDuplicateRegular.agreed_is]; rfl) (by kernel_rfl) (by kernel_rfl) strict]
  exact noMissing

/-- Same bounded GNU command on both sides of the refusal boundary. -/
theorem contrast :
    (DriverGnuDomain.Domain DriverDuplicateRegular.files args ∧
      ClashesFor inv DriverDuplicateRegular.files args) ∧
    (DriverGnuDomain.Domain files args ∧ ¬ ClashesFor inv files args) :=
  ⟨⟨original,DriverDuplicateRegular.clashes⟩,member,noClash⟩

#print axioms strict
#print axioms permissive
#print axioms retained
#print axioms single
#print axioms consistent
#print axioms programs
#print axioms noMissing
#print axioms contrast
end LinkReference.Equivalence.DriverAuditRefusal.Weak
