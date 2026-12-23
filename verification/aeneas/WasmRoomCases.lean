import WasmRoom

/-! The last byte of a padded size ends it. -/
open Aeneas Aeneas.Std Result bald_wasm_room
namespace WasmRoomCases

def RoomEnd : Option (List Nat) :=
  match (padded 5#u32).match with
  | .ok a => some (a.val.map (·.val))
  | _ => none

end WasmRoomCases
