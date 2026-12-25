import LayoutBinOrder

/-! The offsets that a sort gives to three inputs, as they are stored, one write to real rows, and the order of three SHF_LINK_ORDER inputs. -/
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

/-- The sections of file 0 in their order. The first two describe something, the third nothing. -/
def LinkedOrder : Option (List Nat) :=
  let row (last : Bool) (rank offset : Std.U64) (sec : Std.U32) : Linked := ⟨last,rank,offset,⟨0#u32,sec⟩,⟨0#u32⟩⟩
  let rows := [row true 0#u64 0#u64 3#u32,row false 5#u64 1#u64 2#u32,row false 2#u64 9#u64 1#u32]
  match (sort_linked .alone (Slice.from rows (by simp [rows]; scalar_tac))).match with
  | .ok rows => some (rows.val.map fun r => let sec : Std.U32 := r.input.section; sec.val)
  | _ => none

/-- Offset 8 in a section at 100 with rank 3: the key with GNU ld and with LLD. -/
def LinkedKey : List (Option (Nat × Nat)) := [false,true].map fun lld =>
  match (Place.key ⟨100#u64,3#u64⟩ lld 8#u64).match with
  | .ok k => some (k.1.val,k.2.val)
  | _ => none

/-- The rows of two files, as output section and offset, after a write to section 1 of file 1. -/
def RowWrite : Option (List (List (Nat × Nat))) :=
  let row (out : Std.U32) (offset : Std.U64) : bald_layout_placement.Placement := ⟨out,offset⟩
  let file (rows : List bald_layout_placement.Placement) (few : rows.length ≤ 2 := by decide) := Slice.from rows (by scalar_tac)
  let table := Slice.from [file [row 9#u32 0#u64,row 8#u32 4#u64],file [row 7#u32 0#u64,row 9#u32 2#u64]] (by simp; scalar_tac)
  match (SliceSlicePlacement.Insts.Bald_layout_bin_orderRows.set_offset table ⟨1#u32,1#u32⟩ 16#u64).match with
  | .ok rows => some (rows.val.map fun r => r.val.map fun p => let out : Std.U32 := p.out_sec; (out.val,p.offset.val))
  | _ => none

end StoredOffsetsCases
