import WasmBinary

/-! One observation per writer, at sizes where an off-by-one shows. -/
open Aeneas Aeneas.Std Result bald_wasm_binary bald_wasm_memory_policy
namespace WasmByteCases

def written (f : alloc.vec.Vec Std.U8 → Result (alloc.vec.Vec Std.U8)) : Option (List Nat) :=
  match (f (alloc.vec.Vec.new Std.U8)).match with
  | .ok out => some (out.val.map (·.val))
  | _ => none

def two : Slice Std.U8 := (Array.make 2#usize [104#u8,105#u8]).to_slice

def UintByte := written fun out => binary.uint out 5#u32
def SintSign := written fun out => binary.sint out (-1)#i32
def BlobSize := written fun out => binary.blob out two
def NameSize := written fun out => binary.name out (toStr "hi")
def SectionId := written fun out => binary.section out 1#u8 two
def MemoryShared := written fun out => binary.memory_type out ⟨1#u64,.Shared 2#u64,.Standard,false⟩
def MemoryPage := written fun out => binary.memory_type out ⟨1#u64,.Bounded 2#u64,.Byte,true⟩
def PointerWide := written fun out => binary.Pointer.expression (.Wide 1#u64) out
def SizeWidth : Option Nat :=
  match (binary.uint_len 128#u32).match with
  | .ok k => some (UScalar.val (ty := .Usize) k)
  | _ => none
def SizeField : Option (List Nat × Nat) := do
  let (field,k) ← match (binary.uint_bytes 300#u32).match with
    | .ok r => some r
    | _ => none
  some (field.val.map (·.val),k.val)

end WasmByteCases
