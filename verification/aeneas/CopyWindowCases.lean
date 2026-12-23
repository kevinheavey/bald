import OutputPatchWindows

/-! Bytes 1 and 2 of five are a relocation field. The old bytes are 1, the new ones 2. -/
open Aeneas Aeneas.Std Result bald_output_patch_windows
namespace CopyWindowCases

def copied : Option (List Nat) :=
  match (copy_window (.from [1#u8,1#u8,1#u8,1#u8,1#u8] (by simp; scalar_tac))
    { output := ⟨0#usize,5#usize⟩, slot := ⟨0#usize,5#usize⟩,
      input := .from [2#u8,2#u8,2#u8,2#u8,2#u8] (by simp; scalar_tac),
      windows := .Explicit (.from [⟨1#usize,3#usize⟩] (by simp; scalar_tac)) }).match with
  | .ok s => some (s.val.map (·.val))
  | _ => none

def CopyGap := copied
def CopyCursor := copied

end CopyWindowCases
