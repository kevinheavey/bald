import LayoutBinSframe

/-! Two files with two sections each. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_sframe
open bald_layout_placement (Placement)
namespace SframeRetiredCases

private def row (a b : Std.U32) : Slice Placement := .from [⟨a,5#u64⟩,⟨b,6#u64⟩] (by simp; scalar_tac)

private def view : core.ops.deref.DerefMut (Slice Placement) (Slice Placement) where
  derefInst := { deref := fun s => ok s }
  deref_mut := fun s => ok (s,id)

/-- The placements after dropping the first section of the second file. -/
def SframeRetire : Option (List (List (Nat × Nat))) :=
  match (retire view (.from [row 9#u32 8#u32,row 7#u32 6#u32] (by simp; scalar_tac)) (.from [⟨1#u32,0#u32⟩] (by simp; scalar_tac))).match with
  | .ok rows => some (rows.val.map fun r => r.val.map fun p => (p.out_sec.val,p.offset.val))
  | _ => none

end SframeRetiredCases
