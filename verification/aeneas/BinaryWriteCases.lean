import BinaryWrite

/-! Encodings at the edges of a byte group. -/
open Aeneas Aeneas.Std Result bald_binary_write
namespace BinaryWriteCases

def bytes (xs : List Std.U8) : List Nat := xs.map (·.val)

def signed (v : Std.I64) : Option (List Nat) :=
  match (write_sleb128 (alloc.vec.Vec.new Std.U8) v).match with
  | .ok out => some (bytes out.val)
  | _ => none

def field {n : Std.Usize} (xs : Array Std.U8 n) (v : Std.U64) : Option (Bool × List Nat) :=
  match (write_uleb128_fixed xs.to_slice v).match with
  | .ok (fits,out) => some (fits,bytes out.val)
  | _ => none

def SlebSign := signed 64#i64
def SlebLoop := signed 8192#i64
def UlebPadding := field (Array.make 2#usize [85#u8,85#u8]) 5#u64
def UlebFits := (field (Array.make 1#usize [85#u8]) 128#u64).map (·.1)

end BinaryWriteCases
