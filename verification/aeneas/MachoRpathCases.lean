import MachoCore

/-! A path whose command needs padding. -/
open Aeneas Aeneas.Std Result
open bald_macho_core
namespace MachoRpathCases

def RpathSize : Option Nat :=
  match (padded_string_size 12#u32 4#u32).match with
  | .ok r => r.map (·.val)
  | _ => none

/-- The last byte of the command, over a byte that was not zero. -/
def RpathPad : Option Nat :=
  match (put_rpath (Array.to_slice (Array.repeat 16#usize 255#u8)) 0#usize (.from [47#u8] (by simp; scalar_tac))).match with
  | .ok (out,_) => out.val[15]?.map (·.val)
  | _ => none

end MachoRpathCases
