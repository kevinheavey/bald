import OutputApplyUtil

/-! A target four bytes below the relocated place. -/
open Aeneas Aeneas.Std Result bald_output_apply_util
namespace ReachCases

def Pc32Place : Option (Option Nat) :=
  match (pc32_value 0#i64 0#i64 4#i64).match with
  | .ok (.Ok x) => some (some x.val)
  | .ok (.Err _) => some none
  | _ => none

end ReachCases
