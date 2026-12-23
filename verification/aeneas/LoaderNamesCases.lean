import LayoutDynStrings

/-! Two names after a table of three bytes. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
namespace LoaderNamesCases

private def table : alloc.vec.Vec Std.U8 := .from [0#u8,88#u8,0#u8] (by simp; scalar_tac)

/-- The offsets of the names, and the bytes of the table. -/
def LoaderOffsets : Option (List Nat × List Nat) :=
  match (base.append_each table (.from ["ab","c"] (by simp; scalar_tac))).match with
  | .ok (offsets,table) => some (offsets.val.map (·.val),table.val.map (·.val))
  | _ => none

private def lengths : core.iter.traits.collect.IntoIterator (List Std.Usize) Std.Usize (List Std.Usize) where
  iteratorInst := { next := fun xs => ok (xs.head?,xs.tail) }
  into_iter := fun xs => ok xs

/-- The size that is checked before anything is written. -/
def LoaderSize : Option (Option Nat) :=
  match (base.grown lengths 3#usize [2#usize,1#usize]).match with
  | .ok n => some (n.map (·.val))
  | _ => none

end LoaderNamesCases
