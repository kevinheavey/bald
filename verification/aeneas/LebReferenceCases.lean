import BinaryRead

/-! Ten bytes whose number needs 65 bits. -/
open Aeneas Aeneas.Std Result
namespace LebReferenceCases

/-- The value, if the reader accepts the bytes. -/
def LebTooLarge : Option (Option Nat) :=
  match (bald_binary_read.leb128.read_uleb128 (.from (List.replicate 9 128#u8 ++ [2#u8]) (by simp; scalar_tac)) 0#usize).match with
  | .ok (.Ok v,_) => some (some v.val)
  | .ok (.Err _,_) => some none
  | _ => none

end LebReferenceCases
