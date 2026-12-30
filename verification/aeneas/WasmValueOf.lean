import Aeneas
import WasmLinkModule

/-! Bald packs a value type into 32 bits. `value` says which type of the reference such a number stands for. -/
open Aeneas Aeneas.Std Result
open WasmLink (ValType GlobalType)
namespace WasmValues

/-- The signed heap type above bit 9. -/
def heap (ty : Std.U32) : Int := (ty.val / 512 : Nat) - 64

/-- The reference's type for a packed one. -/
def value (ty : Std.U32) : ValType :=
  match ty.val % 256 with
  | 0x7f => .i32
  | 0x7e => .i64
  | 0x7d => .f32
  | 0x7c => .f64
  | 0x7b => .v128
  | 0x63 => .ref true (heap ty)
  | 0x64 => .ref false (heap ty)
  | c => .ref true ((c : Int) - 128)

/-- Bit 8 says whether a global is mutable. -/
def global (ty : Std.U32) : GlobalType := ⟨value ty,ty.val / 256 % 2 = 1⟩

end WasmValues
