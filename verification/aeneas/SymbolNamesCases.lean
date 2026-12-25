import LayoutDynInfo

/-! A name in a small string table. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_info
namespace SymbolNamesCases

/-- The name `ab` goes behind the empty string. -/
def AddedName : Option (Nat × List Nat) :=
  match (dynsym.append_name (.from [0#u8] (by simp; scalar_tac)) (Slice.from [97#u8,98#u8] (by simp; scalar_tac))).match with
  | .ok (at_,table) => some (UScalar.val (ty := .U32) at_,table.val.map UScalar.val)
  | _ => none

end SymbolNamesCases
