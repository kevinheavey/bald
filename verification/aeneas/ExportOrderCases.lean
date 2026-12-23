import LayoutDynGnuOrder

/-! Small runs through each step of the sort. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_gnu_order
namespace ExportOrderCases

/-- Keeps what it is asked to write. -/
private def log : core.ops.function.FnMut (List (Nat × Nat)) (Std.Usize × Std.U32) Unit where
  FnOnceInst := ⟨fun _ _ => ok ()⟩
  call_mut l w := ok ((),l ++ [(w.1.val,w.2.val)])

private def value {α β} (r : Result α) (f : α → β) : Option β :=
  match r.match with
  | .ok a => some (f a)
  | _ => none

private def words {n : Std.Usize} (a : Array Std.U32 n) : List Nat := a.val.map UScalar.val

/-- What a run of two items from position 2 on writes. -/
def LAY2 : Option (List (Nat × Nat)) :=
  value (scatter_run log (Array.make 2#usize [1#u32,0#u32]).to_slice (Array.make 2#usize [0#u32,1#u32]).to_slice 0#u32 2#usize []) (·.2)

/-- The items of a run in each of two groups. -/
def OrderCounts : Option (List Nat) :=
  value (group_counts (Array.make 3#usize [1#u32,3#u32,2#u32]).to_slice 1#u32 2#usize) (·.val.map UScalar.val)

/-- Where the groups of two runs end. -/
def OrderEnds : Option (List Nat) :=
  value (do
    let a ← group_counts (Array.make 3#usize [0#u32,0#u32,1#u32]).to_slice 0#u32 2#usize
    let b ← group_counts (Array.make 1#usize [1#u32]).to_slice 0#u32 2#usize
    prefix_groups (Array.make 2#usize [a,b]).to_slice 2#usize (.new _)) (·.2.val.map UScalar.val)

/-- Three items of the first group by their low bits. -/
def OrderLow : Option (List Nat) :=
  value (fine_order (Array.make 3#usize [0#u32,1#u32,2#u32]).to_slice (Array.make 3#usize [1#u32,0#u32,3#u32]).to_slice 0#usize 2#u32)
    (·.val.map UScalar.val)

end ExportOrderCases
