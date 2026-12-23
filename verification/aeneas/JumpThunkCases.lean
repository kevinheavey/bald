import MachoIncrThunks

/-! The bytes of a jump. -/
open Aeneas Aeneas.Std Result bald_macho_incr_thunks
namespace JumpThunkCases

def bytes (here target : Std.U64) : Option (Option (List Nat)) :=
  match (x86_jump here target).match with
  | .ok out => some (out.map fun code => code.val.map UScalar.val)
  | _ => none

/-- The displacement counts from the end of the jump. -/
def JumpEnd := bytes 0#u64 0x105#u64

/-- The rest of the thunk is not executed. -/
def JumpTrap := (bytes 0#u64 5#u64).map fun out => out.map fun code => code[11]?

end JumpThunkCases
