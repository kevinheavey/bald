import WasmCustoms

/-! One observation for each way in which joining custom sections could go wrong. -/
open Aeneas Aeneas.Std Result bald_wasm_customs
namespace WasmCustomCases

def placed : Option (Option Nat × Nat) :=
  match (parts.place (toStr "__llvm_covfun") 9#u32 5#usize).match with
  | .ok (start, size) => some (start.map (·.val), size.val)
  | _ => none

def CustomGap : Option (Nat × Nat) :=
  match (do
    let bytes ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 1#u8
    parts.join ⟨toStr "notes",alloc.vec.Vec.new _,5#usize⟩ 8#u32 bytes).match with
  | .ok c => some (c.pieces.val.length, c.len.val)
  | _ => none

def CustomAlign := placed
def CustomEnd := placed

end WasmCustomCases
