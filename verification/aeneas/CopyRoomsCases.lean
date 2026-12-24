import LayoutDynCopies

/-! The room of a copy when a larger and a smaller object follow. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_copies
namespace CopyRoomsCases

def CopyShared : List (Option Nat) := [12#u64,4#u64].map fun size =>
  match (Slot.fit ⟨0#usize,.Copy 0#usize,8#u64,8#u64,false,false⟩ size (.Copy 1#usize)).match with
  | .ok r => some r.size.val
  | _ => none

end CopyRoomsCases
