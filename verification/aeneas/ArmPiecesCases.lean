import ArmBe8

/-! The code of a big-endian ARM image, cut out of it and put back. -/
open Aeneas Aeneas.Std Result bald_arm_be8
namespace ArmPiecesCases

/-- Cut two halfwords out of eight bytes, reverse each and put them back. -/
def halfwords : Option (List (List Nat) × List Nat) :=
  let image : Slice Std.U8 := .from [1#u8,2#u8,3#u8,4#u8,5#u8,6#u8,7#u8,8#u8] (by scalar_tac)
  let ranges : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize) := .from [(0#usize,2#usize,2#usize),(6#usize,8#usize,2#usize)] (by scalar_tac)
  match (split_code image ranges).match with
  | .ok (pieces,back) =>
    let swapped := back (.from (pieces.val.map fun (piece,width) => (.from piece.val.reverse (by simp),width))
      (by simp))
    some (pieces.val.map fun (piece,_) => piece.val.map (·.val),swapped.val.map (·.val))
  | _ => none

def Be8Skip := halfwords
def Be8Next := halfwords

end ArmPiecesCases
