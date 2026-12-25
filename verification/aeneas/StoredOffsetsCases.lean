import LayoutBinOrder

/-! The offsets that a sort gives to three inputs, as they are stored, one write to real rows, the order of three SHF_LINK_ORDER inputs, and
two inputs in a new order. -/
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

instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

/-- Section 0 has 5 bytes and alignment 4, section 1 has 3 bytes and alignment 8. -/
instance : ForeignCalls Unit := ⟨fun _ _ input _ => ok (if input.section = 0#u32 then (5#u64,4#u64) else (3#u64,8#u64))⟩

abbrev Table := Slice (Slice bald_layout_placement.Placement)

def output : bald_layout_merge_types.OutputSection where
  «name» := Slice.from [] (by simp)
  flags := 0#u64
  sh_type := 1#u32
  script_command := none
  align := 8#u64
  size := 11#u64
  entsize := 0#u64
  addr := 0#u64
  lma := 0#u64
  offset := 0#u64
  rank := 0#u16
  mbind_node := 0#u16
  inputs := 0#u8
  script_name_primary := false
  backend_metadata := 0#u8
  script_input_policy := 0#u8

private def table : Table :=
  Slice.from [Slice.from [⟨9#u32,0#u64⟩,⟨9#u32,8#u64⟩] (by simp; scalar_tac)] (by simp; scalar_tac)

private def offsets (r : Result ((core.result.Result Unit anyhow.Error) × Table × bald_layout_merge_types.OutputSection)) : Option (List Nat × Nat) :=
  match r.match with
  | .ok (_,rows,out) => some (rows.val.flatMap fun r => r.val.map (·.offset.val),out.size.val)
  | _ => none

/-- The offsets of both sections and the size of their output section, once section 1 is first. -/
def LaidRows : Option (List Nat × Nat) :=
  offsets (lay_out (Slice.from [] (by simp)) () table output (Slice.from [⟨0#u32,1#u32⟩,⟨0#u32,0#u32⟩] (by simp; scalar_tac)))

/-- The same for a list with the old offsets. -/
def LaidReordered : Option (List Nat × Nat) :=
  offsets (lay_out_reordered .alone (Slice.from [] (by simp)) () table output (Slice.from [(8#u64,⟨0#u32,1#u32⟩),(0#u64,⟨0#u32,0#u32⟩)] (by simp; scalar_tac)) false)

end StoredOffsetsCases
