import WasmValueTypes

/-! Packed types at the edges: heap type zero, a mutable global, and an
index map that moves a type. -/
open Aeneas Aeneas.Std Result bald_wasm_value_types
namespace WasmValueCases

def written (r : Result (alloc.vec.Vec Std.U8)) : Option (List Nat) :=
  match r.match with
  | .ok out => some (out.val.map (·.val))
  | _ => none

/-- `(ref n)`. -/
def ref (n : Nat) (h : (n + 64) * 512 + 0x64 < 2 ^ 32 := by decide) : Std.U32 := ⟨BitVec.ofNatLT _ h⟩

def ValueHeap := written (write_value (alloc.vec.Vec.new Std.U8) (ref 5))
def GlobalFlag := written (write_global (alloc.vec.Vec.new Std.U8) (ref 1))
def ConcreteZero :=
  match (concrete (ref 0)).match with
  | .ok o => some (o.map (UScalar.val (ty := .U32)))
  | _ => none
def RemapGlobal :=
  match (remap_value (ref 0 ||| 256#u32) (Array.make 1#usize [7#u32]).to_slice).match with
  | .ok (core.result.Result.Ok ty) => some ty.val
  | _ => none

end WasmValueCases
