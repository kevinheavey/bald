import WasmCompress

/-! A signed number after two bytes that stay. -/
open Aeneas Aeneas.Std Result bald_wasm_compress
namespace WasmCompressCases

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

def shortened : Option (List Nat) :=
  let body := (Array.make 8#usize [16#u8,65#u8,255#u8,255#u8,255#u8,255#u8,127#u8,11#u8]).to_slice
  let edits : List (Std.Usize × Std.Usize × compress.Encoding) := [(2#usize,7#usize,.Number (.Signed (-1)#i64))]
  (get (compress.rewrite_loop0_loop0 (alloc.vec.Vec.from edits (by simp [edits]; scalar_tac)) body
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize)).map (·.1.val.map (·.val))

def ShortCopy := shortened
def ShortSign := shortened

end WasmCompressCases
