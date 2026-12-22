import LayoutRelaxDrift

/-! One deletion that straddles the start, one inside the padding, and one past its end. -/
open Aeneas Aeneas.Std Result bald_layout_relax_drift
namespace DriftPaddingCases

abbrev Range := Std.U32 × Std.U32

def sink : core.ops.function.FnMut (List Range) Range Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut := fun seen r => ok ((),seen ++ [r])

def ranges : Slice Range := Slice.from [(0#u32,1#u32),(1#u32,2#u32),(5#u32,2#u32),(12#u32,4#u32)] (by scalar_tac)

def trim (off last keep : Std.U64) : Option (List (Nat × Nat)) :=
  match (align.trim_padding sink off last keep ranges []).match with
  | .ok (.Ok (),seen) => some (seen.map fun r => (r.1.val,r.2.val))
  | _ => none

def keeps (position alignment skip count : Std.U64) : Option (Option Nat) :=
  match (align.retained position alignment skip count).match with
  | .ok r => some (r.map UScalar.val)
  | _ => none

def DriftSkip := (keeps 5#u64 8#u64 3#u64 9#u64,keeps 5#u64 8#u64 2#u64 9#u64)
def DriftShort := (keeps 5#u64 8#u64 0#u64 3#u64,keeps 5#u64 8#u64 0#u64 2#u64)
def DriftNext := trim 2#u64 10#u64 2#u64
def DriftSplit := trim 2#u64 10#u64 3#u64

end DriftPaddingCases
