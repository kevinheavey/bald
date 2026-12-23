import WasmIncrState

/-! The first offset that a 32-bit field cannot hold. -/
open Aeneas Aeneas.Std Result bald_wasm_incr_state
namespace WasmOffsetCases

def OffsetRange : Option (List Nat) :=
  match (offsets.PatchField.value { «at» := 0#u64, width := .I32, delta := 3#i64 } 4294967303#u64 10#u64).match with
  | .ok (.Ok v) => some (v.val.map (·.val))
  | _ => none

end WasmOffsetCases
