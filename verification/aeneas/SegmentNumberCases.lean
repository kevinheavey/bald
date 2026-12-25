import LayoutSegmentNumbers

/-! Four sections, of which the second and fourth leave the order. The segments hold the first two, the second and the last two. The groups of notes hold
the first section, the fourth one, and the first three. -/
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

end SegmentNumberCases
