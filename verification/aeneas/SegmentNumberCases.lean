import LayoutSegmentNumbers

/-! Four sections, of which the second and fourth leave the order. The segments hold the first two, the second and the last two. The groups of notes hold
the first section, the fourth one, and the first three. `NumberDrops` drops one of two empty sections. -/
open Aeneas Aeneas.Std Result
open bald_layout_segment_numbers
namespace SegmentNumberCases

def before : Slice bald_layout_merge_types.OutputSectionId := .from [7#u32,5#u32,9#u32,2#u32] (by scalar_tac)
def after : Slice bald_layout_merge_types.OutputSectionId := .from [7#u32,9#u32] (by scalar_tac)
def segment (first last : Std.Usize) : bald_layout_placement.Segment := ⟨4#u32,first,last,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64⟩

def NumberSegments : List (Nat × Nat) :=
  match (renumber_segments (.from [segment 0#usize 1#usize,segment 1#usize 1#usize,segment 2#usize 3#usize] (by scalar_tac)) before after).match with
  | .ok out => out.val.map fun s => (s.first.val,s.last.val)
  | _ => []

def NumberNotes : List (Nat × Nat × Nat) :=
  match (do let ends ← note_ends (.from [(0#usize,0#usize,4#u64),(3#usize,3#usize,8#u64),(0#usize,2#usize,8#u64)] (by scalar_tac)) before
            renumber_notes ends.slice after).match with
  | .ok out => out.val.map fun g => (g.1.val,g.2.1.val,g.2.2.val)
  | _ => []

def sized (size : Std.U64) : bald_layout_merge_types.OutputSection :=
  { «name» := Slice.new Std.U8, flags := 2#u64, sh_type := 1#u32, script_command := none, align := 1#u64, size
    entsize := 0#u64, addr := 0#u64, lma := 0#u64, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

def second : core.ops.function.Fn Unit bald_layout_merge_types.OutputSectionId Bool where
  FnMutInst := { FnOnceInst := { call_once := fun _ id => ok (id == 2#u32) }, call_mut := fun f id => ok (id == 2#u32,f) }
  call _ id := ok (id == 2#u32)

def NumberDrops : List Nat :=
  match (drop_empty second (.from [sized 8#u64,sized 0#u64,sized 0#u64,sized 4#u64] (by scalar_tac)) (.from [3#u32,1#u32,2#u32,0#u32] (by scalar_tac)) ()).match with
  | .ok out => out.val.map (UScalar.val (ty := .U32) ·)
  | _ => []

end SegmentNumberCases
