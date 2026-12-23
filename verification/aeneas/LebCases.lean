import BinaryWrite

/-! LEB128 encodings of two and three bytes. -/
open Aeneas Aeneas.Std Result bald_binary_write
namespace LebCases

def written (r : Result (alloc.vec.Vec Std.U8)) : Option (List Nat) :=
  match r.match with
  | .ok out => some (out.val.map (·.val))
  | _ => none

def LebUnsigned := written (write_uleb128 (alloc.vec.Vec.new Std.U8) 128#u64)
def LebSigned := written (write_sleb128 (alloc.vec.Vec.new Std.U8) (-8193)#i64)

end LebCases
