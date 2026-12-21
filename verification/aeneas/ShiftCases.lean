import Coordinate

/-! Exercise both narrowing failures, the first and last selected
records, a tied endpoint and a displacement beyond the 32-bit range. -/
open Aeneas Aeneas.Std Result coordinate
namespace Wasm.ShiftCases

abbrev Table := Slice (Std.Usize × Std.I64)

def edits : Table :=
  .from [(0#usize,(-2)#i64),(5#usize,1#i64),(10#usize,(-3)#i64)] (by scalar_tac)

def address (s : Std.U32) (x : Std.I64) (t := edits) : Option (Option Nat) :=
  match (coordinate s t x).match with
  | .ok (.Ok v) => some (some v.val)
  | .ok (.Err _) => some none
  | _ => none

def ByteZero := address 10#u32 0#i64
def ByteEdge := address 10#u32 5#i64
def ByteCast := address 10#u32 4294967301#i64
def ByteBack := address 10#u32 5#i64
def ByteSkip := address 10#u32 10#i64
def ByteBlank := address 10#u32 4#i64 (.from [(5#usize,1#i64)] (by scalar_tac))
def ByteGrow := address 10#u32 1#i64
def ByteAdd := address 5#u32 (-5)#i64
def ByteSign := address 10#u32 5#i64
def ByteWide := address 1#u32 9223372036854775807#i64
  (.from [(1#usize,(-9223372036854775808)#i64)] (by scalar_tac))
def ByteBelow := address 0#u32 (-1)#i64
def ByteLast := address 0#u32 9223372036854775807#i64
  (.from [(1#usize,(-9223372036854775808)#i64)] (by scalar_tac))
def ByteTie := address 0#u32 5#i64
  (.from [(5#usize,3#i64),(5#usize,(-1)#i64)] (by scalar_tac))

end Wasm.ShiftCases
