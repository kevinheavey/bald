import MachoIncrSlots

/-! Entries at the end of a section and after padding. -/
open Aeneas Aeneas.Std Result bald_macho_incr_slots
namespace SlotTakeCases

/-- The address of the entry and the new cursor. -/
def taken (cursor addr size width : Std.U64) : Option (Option Nat × Nat) :=
  match (take_entry cursor addr size width).match with
  | .ok (entry,after) => some (entry.map UScalar.val,after.val)
  | _ => none

/-- The last entry ends where the section ends. -/
def SlotRoom := taken 8#u64 4096#u64 16#u64 8#u64

/-- A stub starts at a multiple of its width. -/
def SlotPadding := taken 4#u64 4096#u64 64#u64 6#u64

end SlotTakeCases
