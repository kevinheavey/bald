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

instance : Foreign Unit := ⟨Unit⟩
instance : ForeignCalls Unit := ⟨fun _ _ room _ => ok room⟩

/-- Five bytes of value 1. Two new bytes go to 1 and 2, a moved field to 2, and zeros to 3. -/
def resized : Option (List Nat) :=
  match (write_operation (σ := Unit) (.from [1#u8,1#u8,1#u8,1#u8,1#u8] (by simp; scalar_tac))
    (.Resize { output := ⟨1#usize,3#usize⟩, slot := ⟨1#usize,4#usize⟩,
               input := .from [2#u8,2#u8] (by simp; scalar_tac),
               writes := ⟨.from [⟨⟨2#usize,3#usize⟩,Array.make 8#usize [7#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]⟩] (by simp; scalar_tac)⟩ })
    { arch := .X86_64, lld := false, exec_ranges := .from [] (by simp) }).match with
  | .ok s => some (s.val.map (·.val))
  | _ => none

def WriteSlack := resized

end CopyWindowCases
