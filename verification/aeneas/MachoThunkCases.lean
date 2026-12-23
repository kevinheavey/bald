import MachoThunks

/-! Thunks at the edges of a page and of a branch's reach. -/
open Aeneas Aeneas.Std Result bald_macho_thunks
namespace MachoThunkCases

def word (l : List Std.U8) (k : Nat) : Nat :=
  ((l.drop k).take 4).foldr (fun b rest => b.val + 256 * rest) 0

/-- The first word of a thunk, or none if the encoder refuses it. -/
def first (at_ target : Std.U64) : Option (Option Nat) :=
  match (encode at_ target).match with
  | .ok (.Ok bytes) => some (some (word bytes.val 0))
  | .ok (.Err _) => some none
  | _ => none

def reach (place target : Std.U64) : Option Bool :=
  match (direct place target).match with
  | .ok b => some b
  | _ => none

def ThunkPage := first 0xffc#u64 0x8001000#u64
def ThunkRange := first 0#u64 0x100000000#u64
def ThunkReach := reach 0#u64 0x8000000#u64
def ThunkAlign := reach 0#u64 2#u64

end MachoThunkCases
