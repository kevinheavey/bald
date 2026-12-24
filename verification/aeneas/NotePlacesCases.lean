import LayoutGnuNotes

/-! Where the notes of small links go. -/
open Aeneas Aeneas.Std Result bald_layout_gnu_notes
namespace NotePlacesCases

private def output (called : Slice Std.U8) (flags : Std.U64) (kind : Std.U32) (rank : Std.U16) : bald_layout_merge_types.OutputSection :=
  { «name» := called, flags, sh_type := kind, script_command := none, align := 4#u64, size := 1#u64, entsize := 0#u64, addr := 0#u64
    lma := 0#u64, offset := 0#u64, rank, mbind_node := 0#u16, inputs := 1#u8, script_name_primary := false, backend_metadata := 0#u8
    script_input_policy := 0#u8 }

private def rodata := (Array.make 7#usize [46#u8,114#u8,111#u8,100#u8,97#u8,116#u8,97#u8]).to_slice
private def text := (Array.make 5#usize [46#u8,116#u8,101#u8,120#u8,116#u8]).to_slice
private def property := (Array.make 18#usize [46#u8,110#u8,111#u8,116#u8,101#u8,46#u8,103#u8,110#u8,117#u8,46#u8,112#u8,114#u8,111#u8,112#u8,101#u8,114#u8,116#u8,121#u8]).to_slice
private def other := (Array.make 1#usize [97#u8]).to_slice

private def ranks : core.ops.function.FnOnce Unit Unit (alloc.vec.Vec Std.Usize) := ⟨fun _ _ => ok (alloc.vec.Vec.new _)⟩

private def shown (r : Result (List Std.U32)) : Option (List Nat) :=
  match r.match with
  | .ok l => some (l.map UScalar.val)
  | _ => none

/-- A shared library with a note, and a `.rodata` without memory. The note stays with the read-only data, section 0. -/
def NoteRodata : Option (List Nat) := shown do
  let secs : Slice _ := (Array.make 4#usize [output other 2#u64 1#u32 20#u16,output other 3#u64 1#u32 40#u16,output rodata 0#u64 1#u32 90#u16,
    output other 2#u64 7#u32 20#u16]).to_slice
  let out ← place ranks secs (Array.make 4#usize [3#u32,0#u32,1#u32,2#u32]).to_slice true ()
  ok out.val

/-- The property note goes behind the code and the read-only data. -/
def NoteProperty : Option (List Nat) := shown do
  let secs : Slice _ := (Array.make 4#usize [output property 2#u64 7#u32 5#u16,output text 6#u64 1#u32 15#u16,output other 2#u64 1#u32 20#u16,
    output other 3#u64 1#u32 40#u16]).to_slice
  let out ← move_property_after_text secs (Array.make 4#usize [0#u32,1#u32,2#u32,3#u32]).to_slice
  ok out.val

end NotePlacesCases
