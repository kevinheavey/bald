import WasmRelocField

/-! Fields at the edges of the tables and ranges. -/
open Aeneas Aeneas.Std Result bald_wasm_reloc_field
namespace WasmFieldCases

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

def written {n : Std.Usize} (kind : Std.U8) (field : Array Std.U8 n) (v : Std.U64) : Option (List Nat) :=
  (get (write kind field.to_slice v)).map (·.2.val.map (·.val))

def stored (r : Result (Option Std.U64)) : Option (Option Nat) := (get r).map (·.map (·.val))

def found : Number → Int
  | .Unsigned v => v.val
  | .Signed v => v.val

def FieldKind := (get (do
  let encoding ← RelocEncoding.for_kind 26#u8
  encoding.width)).map (·.val)
def FieldHeap := get (signed 6#u8)
def FieldOperand := get (Operand.accepts .Global 2#u8)
def FieldRelative := get (module_relative 27#u8)
def FieldSign := written 4#u8 (Array.repeat 5#usize 0#u8) 2147483648#u64
def FieldAddress := stored (address 3#u8 4294967296#i128 18446744073709551615#u64)
def FieldSlot := (get (slot 24#u8 5#u64 1#u64)).map (·.val)
def FieldRead := (get (read_leb 4#u8 (Array.make 5#usize [128#u8,128#u8,128#u8,128#u8,112#u8]).to_slice)).map (·.map found)

end WasmFieldCases
