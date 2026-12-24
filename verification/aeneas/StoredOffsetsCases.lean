import LayoutBinOrder

/-! The offsets that a sort gives to three inputs, as they are stored. -/
open Aeneas Aeneas.Std Result bald_layout_bin_order
namespace StoredOffsetsCases

/-- Rows that keep a list of what they are told: file, section and offset. -/
def written : Rows (List (Nat × Nat × Nat)) := ⟨fun rows input offset =>
  let file : Std.U32 := input.file
  let sec : Std.U32 := input.section
  ok (rows ++ [(file.val,sec.val,offset.val)])⟩

def StoredPlace : Option (List (Nat × Nat × Nat)) :=
  let id (file sec : Std.U32) : bald_input_types.InputSectionId := ⟨file,sec⟩
  let pairs := [(id 1#u32 4#u32,0#u64),(id 0#u32 2#u32,8#u64),(id 1#u32 3#u32,16#u64)]
  match (store written (core.iter.traits.iterator.IteratorSliceIter _) [] ⟨Slice.from pairs (by simp [pairs]; scalar_tac),0⟩).match with
  | .ok rows => some rows
  | _ => none

end StoredOffsetsCases
