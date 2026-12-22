import ValidateDispatch

/-! One entry at 0x1000 whose last jump goes back to a header at 0xff0. -/
open Aeneas Aeneas.Std Result bald_validate_dispatch
namespace DispatchStubCases

def entry : Std.Array Std.U8 16#usize := Array.make 16#usize
  [255#u8,37#u8,10#u8,0#u8,0#u8,0#u8,104#u8,7#u8,0#u8,0#u8,0#u8,233#u8,224#u8,255#u8,255#u8,255#u8]

def read (place : Std.U64) : Option (Option (Nat × Nat)) :=
  match (decode entry place 4080#u64).match with
  | .ok r => some (r.map fun (slot,index) => (slot.val,index.val))
  | _ => none

def DispatchSlot := read 4096#u64
def DispatchHeader := read 4096#u64
def DispatchIndex := read 4096#u64

end DispatchStubCases
