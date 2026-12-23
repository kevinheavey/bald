import InputName

/-! A file whose inode and change time mix to nothing. -/
open Aeneas Aeneas.Std Result bald_input_name
namespace RelinkStampCases

def RelinkZeroStamp : Option Bool :=
  match (fold_stamp 0#u64 0#u64).match with
  | .ok stamp => some (stamp.val == 0)
  | _ => none

end RelinkStampCases
