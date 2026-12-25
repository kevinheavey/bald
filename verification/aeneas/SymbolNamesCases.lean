import LayoutDynInfo

/-! A name in a small string table. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_info
namespace SymbolNamesCases

/-- The name `ab` goes behind the empty string. -/
def AddedName : Option (Nat × List Nat) :=
  match (dynsym.append_name (.from [0#u8] (by simp; scalar_tac)) (Slice.from [97#u8,98#u8] (by simp; scalar_tac))).match with
  | .ok (at_,table) => some (UScalar.val (ty := .U32) at_,table.val.map UScalar.val)
  | _ => none

/-- The rows of the globals 0 and 1, which stand in the table the other way round. -/
def NumberedRows : Option (List Nat) :=
  match (dynsym.number_rows (.Dense (.from [0#u32,0#u32] (by simp; scalar_tac))) (Slice.from [1#u32,0#u32] (by simp; scalar_tac))).match with
  | .ok (.Dense v) => some (v.val.map fun d => UScalar.val (ty := .U32) d)
  | _ => none

end SymbolNamesCases
