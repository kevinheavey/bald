import SframeRetired

/-! Two files with two sections each. The second section of the first file is an SFrame input. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_sframe
open bald_input_types (InputSectionId)
open bald_layout_placement (Placement)
namespace SframeRetired

/-- A row is its own list of placements. -/
def plain : core.ops.deref.DerefMut (Slice Placement) (Slice Placement) := { derefInst := ⟨fun r => ok r⟩, deref_mut := fun r => ok (r,fun t => t) }
def one (n : Std.U64) : Placement := ⟨3#u32,n⟩
def files : Slice (Slice Placement) := .from [.from [one 0#u64,one 16#u64] (by simp; scalar_tac),.from [one 32#u64,one 48#u64] (by simp; scalar_tac)] (by simp; scalar_tac)
def merged : Slice InputSectionId := .from [⟨0#u32,1#u32⟩] (by simp; scalar_tac)

/-- Only that placement is dropped, and the others stay. -/
theorem retire_example : ∃ rows', retire plain files merged = ok rows' ∧ (∃ p, at_ (·.val) rows'.val 0 1 = some p ∧ p.out_sec ≠ (one 0#u64).out_sec) ∧
    at_ (·.val) rows'.val 0 0 = some (one 0#u64) ∧ at_ (·.val) rows'.val 1 1 = some (one 48#u64) := by
  obtain ⟨rows',run,all⟩ := retire_exact plain (·.val) ⟨fun r => ⟨r,fun t => t,rfl,rfl,fun _ => rfl⟩⟩ files merged (by simp [merged,files,at_])
  refine ⟨rows',run,?_,?_,?_⟩
  · rw [all]; simp [files,at_,names,merged,one,bald_layout_placement.DROPPED,bald_layout_placement.PlacementTarget.DROPPED]
  · rw [all]; simp [files,at_,names,merged]
  · rw [all]; simp [files,at_,names,merged]

#print axioms retire_example
end SframeRetired
