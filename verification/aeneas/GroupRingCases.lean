import GcState

/-! Sections 1, 3 and 4 of five are a group. -/
open Aeneas Aeneas.Std Result bald_gc_state
namespace GroupRingCases

/-- The next member after each section. -/
def GroupMembers : Option (List (Option Nat)) :=
  match (link_members (.from (List.replicate 5 4294967295#u32) (by simp; scalar_tac)) (.from [1#u32,3#u32,4#u32] (by simp; scalar_tac))).match with
  | .ok next => some (next.val.map fun n => if n = 4294967295#u32 then none else some n.val)
  | _ => none

end GroupRingCases
