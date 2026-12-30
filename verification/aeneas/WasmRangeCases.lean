import WasmMemoryValues

/-! One observation for each way in which the range of a section could be wrong. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_values
namespace WasmRangeCases

def items (T : Type) : core.iter.traits.iterator.Iterator (List T) T := { next := fun rest => ok (rest.head?, rest.tail) }

abbrev Key := Std.Usize × Std.Usize

/-- A segment's range is in its key. -/
def spans : core.ops.function.Fn Unit Key (Std.U64 × Std.U64) := by
  refine { FnMutInst := { FnOnceInst := { call_once := fun _ k => ok (UScalar.cast .U64 k.1, UScalar.cast .U64 k.2) }, call_mut := fun _ k => ok ((UScalar.cast .U64 k.1, UScalar.cast .U64 k.2), ()) }, call := fun _ k => ok (UScalar.cast .U64 k.1, UScalar.cast .U64 k.2) }

/-- The range of section `a`, which has two segments and a thread-local. -/
def range : Option (Option (Nat × Nat)) :=
  match (range.ranges (items Str) (items (Str × Bool × Key)) spans [toStr "a", toStr ""]
      [(toStr "a", false, 8#usize, 12#usize), (toStr "b", false, 12#usize, 16#usize), (toStr "a", false, 16#usize, 20#usize), (toStr "a", true, 24#usize, 28#usize)] ()).match with
  | .ok found => ((found : List (Str × Option (Std.U64 × Std.U64))).lookup (toStr "a")).map fun r => r.map fun r => (r.1.val, r.2.val)
  | _ => none

def RangeAround := range
def RangeSection := range
def RangeBound : Option Nat := match (range.bound (some (3#u64, 5#u64)) true 0#u64).match with
  | .ok n => some n.val
  | _ => none

end WasmRangeCases
