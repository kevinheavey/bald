import InputPatchCompare

/-! Five bytes with relocation fields at 0 and 3, compared with old bytes that differ in one place. -/
open Aeneas Aeneas.Std Result bald_input_patch_compare
namespace CompareGapsCases

def section_ : bald_input_fingerprint.SecFp :=
  { sechash := 0#u64, winhash := 0#u64, eligible := true, pad := false, executable := false, body := ⟨0#usize,5#usize⟩, rela := none,
    alloc := true, relocated := true, check := .Output }

/-- What changed: nothing, something, or these gaps. -/
def compared (windows : List bald_input_patch_spans.PatchWindow) (few : windows.length ≤ 2) (old : Std.Array Std.U8 5#usize) :
    Option (List (Nat × Nat × Nat)) :=
  match (compare_output (.Explicit (.from windows (by scalar_tac))) section_
    (.from [1#u8,1#u8,1#u8,1#u8,1#u8] (by simp; scalar_tac)) (some (0#u64,5#u64)) none old.to_slice).match with
  | .ok .Unchanged => some []
  | .ok (.Gaps v) => some (v.val.map fun (c : bald_input_patch_spans.GapCopy) => (c.input_start.val,c.input_end.val,c.output_start.val))
  | _ => none

/-- One window, and a difference in the bytes after it. -/
def CompareTail := compared [⟨0#usize,1#usize⟩] (by decide) (.make 5#usize [1#u8,1#u8,1#u8,1#u8,2#u8])
/-- Two windows, and a difference between them. -/
def CompareGap := compared [⟨0#usize,1#usize⟩,⟨3#usize,4#usize⟩] (by decide) (.make 5#usize [1#u8,1#u8,2#u8,1#u8,1#u8])
def CompareMany := compared [⟨0#usize,1#usize⟩,⟨3#usize,4#usize⟩] (by decide) (.make 5#usize [1#u8,1#u8,2#u8,1#u8,1#u8])

end CompareGapsCases
