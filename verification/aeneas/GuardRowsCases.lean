import PeGuardRows

/-! Two addresses are added to a table with a row, and two rows are stored. -/
open Aeneas Aeneas.Std Result bald_pe_guard_rows
namespace GuardRowsCases

def GuardAdd : Option (List Nat) :=
  match (add ⟨.from [9#u32] (by simp; scalar_tac)⟩ (.from [some 7#u64,none] (by simp; scalar_tac))).match with
  | .ok (_,rows) => some (rows.val.map (·.val))
  | _ => none

def GuardStore : Option (List Nat) :=
  match (store (.from (List.replicate 8 0#u8) (by simp; scalar_tac)) (.from [257#u32,2#u32] (by simp; scalar_tac))).match with
  | .ok bytes => some (bytes.val.map (·.val))
  | _ => none

end GuardRowsCases
