import InputPatchSpans

/-! Two windows at offset 1 of a buffer, as the view gives them back. -/
open Aeneas Aeneas.Std Result bald_input_patch_spans bald_input_patch_spans.union
namespace RegularWindowCases

def shape (stride width len : Std.Usize) : Option (List (Nat × Nat)) :=
  match (do
    let made ← RegularWindows.with_width 1#usize stride 2#usize width len
    match made with
    | none => ok none
    | some r => do
      let view ← RegularWindows.view r
      let a ← WindowView.get view 0#usize
      let b ← WindowView.get view 1#usize
      ok (some ([a,b].filterMap fun (w : Option bald_input_patch_spans.PatchWindow) => w.map fun (p : bald_input_patch_spans.PatchWindow) => (p.start.val,p.end.val)))).match with
  | .ok o => o
  | _ => none

/-- Adjacent windows do not overlap. -/
def RegularStride := shape 8#usize 8#usize 20#usize
/-- The last window may end with the buffer. -/
def RegularEnd := shape 12#usize 8#usize 21#usize
def RegularWidth := shape 8#usize 4#usize 20#usize

/-- Three bytes of twenty are deleted in the first of two windows. -/
def moved (cut : Std.U32 × Std.U32) : Option (List (Nat × Nat × Nat)) :=
  match (gap_copies (.from [⟨2#usize,8#usize⟩,⟨12#usize,16#usize⟩] (by simp; scalar_tac)) (.from [cut] (by simp; scalar_tac)) 20#usize).match with
  | .ok (some v) => some (v.val.map fun c => (c.input_start.val,c.input_end.val,c.output_start.val))
  | _ => none
def CopyPlace := moved (4#u32,3#u32)
/-- This one runs over the end of its window. -/
def CopyWindow := moved (6#u32,3#u32)

end RegularWindowCases
