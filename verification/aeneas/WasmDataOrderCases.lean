import WasmDataOrder

/-! Tie in a displaced bucket, with deliberately scrambled offsets.
An already ordered input checks the initial range independently. -/
open Aeneas Aeneas.Std Result bald_wasm_data_order data_order
namespace WasmDataOrderCases

abbrev Rows := Slice (Std.U8 × Std.Usize)
def test (rows : Rows) : Option (List Nat) :=
  match (counting_order rows).match with
  | .ok v => some (v.val.map UScalar.val)
  | _ => none

def moved := test (.from [(2#u8,9#usize),(0#u8,9#usize),(2#u8,0#usize),(1#u8,8#usize)] (by scalar_tac))
def RankSeed := test (.from [(0#u8,8#usize),(0#u8,2#usize),(4#u8,0#usize)] (by scalar_tac))
def RankKey := moved
def RankWhen := moved
def RankBucket := moved
def RankCount := moved
def RankPrefix := moved
def RankTotal := moved
def RankSlot := moved
def RankStore := moved
def RankId := moved
def RankAdvance := moved

/-- Segments of four kinds, of which the third comes first in the output and the first and last are thread-local. -/
def names (r : Std.Usize × Std.Usize) : Str × Bool :=
  match r.2.val with
  | 0 | 3 => (toStr ".tdata", true)
  | 1 => (toStr ".tdata", false)
  | 2 | 5 => (toStr ".data", false)
  | _ => (toStr ".rodata", false)

def key : core.ops.function.Fn Unit (Std.Usize × Std.Usize) (Str × Bool) where
  FnMutInst := { FnOnceInst := { call_once := fun _ r => ok (names r) }, call_mut := fun _ r => ok (names r, ()) }
  call := fun _ r => ok (names r)

/-- The data in order, and where each output segment starts. -/
def groups : Option (List Nat × List Nat) :=
  match (by_output_segment key (.from [(0#usize,0#usize),(0#usize,1#usize),(0#usize,2#usize),(0#usize,3#usize),(0#usize,4#usize),(0#usize,5#usize)]
    (by scalar_tac)) ()).match with
  | .ok (starts, data) => some (data.val.map (·.2.val), starts.val.map UScalar.val)
  | _ => none
def GroupCount := groups
def GroupKey := groups
def GroupStart := groups
def GroupPlace := groups
def GroupStore := groups
def GroupStay := groups

end WasmDataOrderCases
