import LayoutBinOrdering

/-! The inputs of `.text`, output section 7, in two files. -/
open Aeneas Aeneas.Std Result bald_layout_bin_ordering
namespace GnuTextCases

/-- The offset, the file and the section of each. -/
def TextInputs : Option (List (Nat × Nat × Nat)) :=
  let row (out : Std.U32) (offset : Std.U64) : bald_layout_placement.Placement := ⟨~~~out,offset⟩
  let file (rows : List bald_layout_placement.Placement) (few : rows.length ≤ 3 := by decide) := Slice.from rows (by scalar_tac)
  let rows := Slice.from [file [row 7#u32 32#u64,row 8#u32 0#u64,row 7#u32 0#u64],file [row 7#u32 16#u64]] (by simp; scalar_tac)
  match (gnu_text.placed_inputs .alone rows 7#u32).match with
  | .ok list => some (list.val.map fun e => let file : Std.U32 := e.2.file; let sec : Std.U32 := e.2.section; (e.1.val,file.val,sec.val))
  | _ => none

end GnuTextCases
