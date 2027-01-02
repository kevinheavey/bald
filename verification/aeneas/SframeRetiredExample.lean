import SframeRetired

/-! Two files with two sections each. The second section of the first file is an SFrame input. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_sframe
open bald_input_types (InputSectionId)
open bald_layout_placement (Placement)
namespace SframeRetired

def one (n : Std.U64) : Placement := ⟨3#u32,n⟩
def files : Slice (Slice Placement) := .from [.from [one 0#u64,one 16#u64] (by simp; scalar_tac),.from [one 32#u64,one 48#u64] (by simp; scalar_tac)] (by simp; scalar_tac)
def merged : Slice InputSectionId := .from [⟨0#u32,1#u32⟩] (by simp; scalar_tac)

/-- Only that placement is dropped, and the others stay. -/
theorem retire_example : ∃ rows', retire files merged = ok rows' ∧ (∃ p, at_ rows'.val 0 1 = some p ∧ p.out_sec ≠ (one 0#u64).out_sec) ∧
    at_ rows'.val 0 0 = some (one 0#u64) ∧ at_ rows'.val 1 1 = some (one 48#u64) := by
  obtain ⟨rows',run,all⟩ := retire_exact files merged (by simp [merged,files,at_])
  refine ⟨rows',run,?_,?_,?_⟩
  · rw [all]; simp [files,at_,names,merged,one,bald_layout_placement.DROPPED,bald_layout_placement.PlacementTarget.DROPPED]
  · rw [all]; simp [files,at_,names,merged]
  · rw [all]; simp [files,at_,names,merged]

#print axioms retire_example
end SframeRetired
