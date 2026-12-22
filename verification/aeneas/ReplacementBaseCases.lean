import ValidateReplacement

/-! A PC-relative field at 0x1000 holding -4, for a symbol at offset 0x10. -/
open Aeneas Aeneas.Std Result bald_validate_replacement
namespace ReplacementBaseCases

def solve (place value : Std.U64) (addend : Std.I64) : Option (Option Nat) :=
  let bytes : Std.Array Std.U8 4#usize := Array.make 4#usize [252#u8,255#u8,255#u8,255#u8]
  match ((anchor.Field.Relative place bytes).base value addend).match with
  | .ok r => some (r.map (·.val))
  | _ => none

def AnchorAddend := solve 4096#u64 16#u64 (-4)#i64
def AnchorWrap := solve 4096#u64 8192#u64 (-4)#i64

end ReplacementBaseCases
