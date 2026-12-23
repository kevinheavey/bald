import MachoLinkedit

/-! Small sizes for the tables, and a table of two bytes between zeros. -/
open Aeneas Aeneas.Std Result
open bald_macho_linkedit
namespace MachoLinkeditCases

/-- How many bytes the plan writes. -/
def MAC1 : Option Nat :=
  match (plan_append 2#usize 0#usize (.from [(4#usize,2#usize)] (by simp; scalar_tac)) 10#usize).match with
  | .ok (some r) => some (r.val.map (·.2.val)).sum
  | _ => none

/-- Where the strings start behind nine tables of one byte. -/
def X101 : Option Nat :=
  match (place 0#u32 (Array.make 9#usize (List.replicate 9 1#u32) (by simp)) 0#u32 3#u32 false).match with
  | .ok (.Ok a) => a.val[9]?.map (·.val)
  | _ => none

end MachoLinkeditCases
