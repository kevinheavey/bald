import LayoutNoteGroups

/-! The first and last place and the alignment of each group of notes, and the segment of a group. -/
open Aeneas Aeneas.Std Result bald_layout_note_groups
namespace NoteGroupCases

def «section» (kind : Std.U32) (flags align : Std.U64) : bald_layout_merge_types.OutputSection :=
  { «name» := Slice.new Std.U8, flags, sh_type := kind, script_command := none, align
    size := 16#u64, entsize := 0#u64, addr := 0#u64, lma := 0#u64, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

def note := «section» 7#u32 2#u64

def groups (ss : List bald_layout_merge_types.OutputSection) : Option (List (Nat × Nat × Nat)) :=
  let order : List Std.U32 := [0#u32,1#u32,2#u32,3#u32]
  match (note_groups (.from (ss.take 4) (by scalar_tac)) (.from (order.take ss.length) (by simp [order]; scalar_tac)) (none,Slice.new _) (Slice.new _)).match with
  | .ok v => some (v.val.map fun g => (g.1.val,g.2.1.val,g.2.2.val))
  | _ => none

/-- Another section between notes. -/
def NoteGap := groups [note 4#u64,note 4#u64,«section» 1#u32 2#u64 4#u64,note 4#u64]

/-- Notes with other alignments. -/
def NoteAlign := groups [note 4#u64,note 4#u64,note 8#u64]

/-- A writable note is in another LOAD. -/
def NoteWritable := groups [note 4#u64,«section» 7#u32 3#u64 4#u64]

/-- Offset, address, size and alignment of the segment of two notes at 0x1000 and 0x1010. -/
def NoteSpan :=
  let notes := [{ note 4#u64 with addr := 4096#u64, offset := 512#u64 }, { note 4#u64 with addr := 4112#u64, offset := 528#u64 }]
  match (note_segment (.from (notes.take 4) (by scalar_tac)) (.from ([0#u32,1#u32].take 4) (by scalar_tac)) (0#usize,1#usize,4#u64)).match with
  | .ok s => some (s.offset.val,s.address.val,s.size.val,s.align.val)
  | _ => none

end NoteGroupCases
