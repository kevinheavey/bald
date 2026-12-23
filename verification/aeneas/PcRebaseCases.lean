import InputPatchRelocs

/-! Move fields of each width in both byte orders. -/
open Aeneas Aeneas.Std Result bald_input_patch_relocs
namespace PcRebaseCases

def move (w : width.ScalarWidth) (old new : Std.U32) (big : Bool) (bytes : List Std.U8)
    (h : bytes.length ≤ Usize.max := by simp; scalar_tac) : Option (Option (List Nat)) :=
  match (width.RelocTransplant.project_pc ⟨old,new,.Pc w⟩ (Slice.from bytes h) big).match with
  | .ok out => some (out.map fun field => field.val.map (·.val))
  | _ => none

abbrev ones : List Std.U8 := [254#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8]

def PcHalf := [move .B2 7#u32 3#u32 false [1#u8,2#u8],move .B2 7#u32 3#u32 true [1#u8,2#u8]]
def PcWord := [move .B4 7#u32 3#u32 false [1#u8,2#u8,3#u8,4#u8],move .B4 3#u32 7#u32 true [1#u8,2#u8,3#u8,4#u8]]
def PcWide := [move .B8 7#u32 3#u32 false ones,move .B8 7#u32 3#u32 true ones]
/-- The largest two-byte number cannot move up. -/
def PcEdge := [move .B2 1#u32 0#u32 false [255#u8,127#u8],move .B2 0#u32 0#u32 false [255#u8,127#u8]]

end PcRebaseCases
