import SystemImportPlaces
import JoinWitness

/-! The slots of the second link: a PLT entry for `f`, a word of the GOT for `v`, and one word of `.data` that the loader fills.
None of them can be left out (`all_needed`). -/
namespace SystemImport
open LinkReference LinkEvaluate LinkReference.Equivalence SystemLink.Meaning SystemLink.Stages SystemLink.Stages.Slots
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
-- The keys of the five symbols of `m.o`. `f` has 1 and `v` has 3.
evaluated keys : List Nat := (List.range 5).map (fate.link.key 0)
def call : Std.HashSet Nat := Std.HashSet.emptyWithCapacity.insert 1
def word : Std.HashSet (SystemLink.Slot × Nat) := Std.HashSet.emptyWithCapacity.insert (.address,3)
def fill : Std.HashSet ((Nat × Nat) × Nat) := Std.HashSet.emptyWithCapacity.insert ((0,3),0)
def slots : Slots := ⟨word,call,.emptyWithCapacity,fill,.emptyWithCapacity⟩
noncomputable def all : Selection := ⟨fate.options,fate.link,grownAtoms,direct_,[]⟩
theorem grown_is : program.grown [] = all := by
  have a : (program.grown []).atoms = grownAtoms := grownAtoms_is
  unfold all; rw [← a]; rfl
theorem served : lacking all slots (fun _ _ => false) (fun _ => true) = [] := by cbv
/-- None of the three can be left out, if no instruction is changed. -/
theorem all_needed : ((lacking all {slots with calls := .emptyWithCapacity} (fun _ _ => false) fun _ => true).isEmpty ||
    (lacking all {slots with words := .emptyWithCapacity} (fun _ _ => false) fun _ => true).isEmpty ||
    (lacking all {slots with filled := .emptyWithCapacity} (fun _ _ => false) fun _ => true).isEmpty) = false := by cbv
theorem slotted : JoinWitness.Slotted files args := by
  intro p extra asked allowed
  cases JoinWitness.asks_one asked asks
  have gc : program.options.gc = false := by kernel_rfl
  have none_ : extra = [] := by
    unfold Selection.allows at allowed
    simpa [gc] using allowed
  subst none_
  rw [grown_is]
  exact ⟨slots,fun _ _ => false,enough_of_lacking served⟩
end SystemImport
