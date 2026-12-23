import LayoutBinMergeParts

/-! Three strings cut into parts of at least two bytes. -/
open Aeneas Aeneas.Std Result bald_layout_bin_merge_parts
namespace MergePartsCases

def PartsCut : Option (List (Nat × Nat)) :=
  match (cut (Slice.from [97#u8,0#u8,98#u8,99#u8,0#u8,100#u8,0#u8] (by simp; scalar_tac)) 2#usize).match with
  | .ok ps => some (ps.val.map fun r => (r.start.val,r.end.val))
  | _ => none

end MergePartsCases
