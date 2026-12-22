import IncrementalSlots

/-! Slots at a rung boundary and just above a multiple of 16. -/
open Aeneas Aeneas.Std Result bald_incremental_slots
namespace SlotCases

def value (r : Result (Option Std.U64)) : Option (Option Nat) :=
  match r.match with
  | .ok x => some (x.map (·.val))
  | _ => none

def SlotRungEdge := value (checked_incremental_slot 32#u64)
def SlotRoundUp := value (checked_code_slot 1#u64 .Sixteenth)

end SlotCases
