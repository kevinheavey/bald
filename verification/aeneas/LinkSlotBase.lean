import LinkSlotContext

/-! The normalization works with arbitrary unused fields, with this
particular choice providing a witness on every host. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types
namespace LinkReference.Slots
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def Base.example : Base := by
  repeat' first | exact none | exact default | exact ⟨0⟩ | exact Nat.zero_le _ | constructor!

end LinkReference.Slots
