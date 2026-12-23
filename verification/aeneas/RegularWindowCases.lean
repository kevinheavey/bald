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

end RegularWindowCases
