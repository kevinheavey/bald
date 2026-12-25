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

/-- Seven globals and an alias, and two buckets. Row 1 is not hashed if `first` is 2. -/
private def moved (first : Std.U32) : Option DynsymTables :=
  value (order .alone {
    dynstr := (Array.make 1#usize [0#u8]).to_slice
    dynsyms := .from [10#u32,11#u32,12#u32,13#u32,14#u32,15#u32,16#u32,17#u32,18#u32] (by simp; scalar_tac)
    name_offsets := .from [20#u32,21#u32,22#u32,23#u32,24#u32,25#u32,26#u32,27#u32,28#u32] (by simp; scalar_tac)
    hashes := .from [⟨0#u32,1#u32⟩,⟨0#u32,3#u32⟩,⟨0#u32,4#u32⟩,⟨0#u32,5#u32⟩,⟨0#u32,6#u32⟩,⟨0#u32,7#u32⟩,⟨0#u32,8#u32⟩,⟨0#u32,9#u32⟩,⟨0#u32,11#u32⟩,⟨0#u32,12#u32⟩]
      (by simp; scalar_tac)
    map := .Sparse ⟨[]⟩
    aliases := (Array.make 1#usize [⟨30#u32,0#u32,0#u32,0#u8,false,false,0#u64⟩]).to_slice
    versym := .from [0#u16,1#u16,2#u16,3#u16,4#u16,5#u16,6#u16,7#u16,8#u16,9#u16,10#u16] (by simp; scalar_tac)
    symoffset := first } true false) id

/-- The globals in their new order. -/
def MovedGlobals : Option (List Nat) := (moved 2#u32).map (·.dynsyms.val.map UScalar.val)

/-- The versions of the rows. -/
def MovedVersions : Option (List Nat) := (moved 2#u32).map (·.versym.val.map UScalar.val)

/-- The row of the alias, and its name. -/
def MovedAlias : Option (List (Nat × Nat)) := (moved 2#u32).map (·.aliases.val.map fun a => (UScalar.val (ty := .U32) a.index,UScalar.val (ty := .U32) a.«name»))

/-- The rows that the map gives. -/
def MovedRows : Option (List (Nat × Nat)) := (moved 2#u32).map fun t => match t.map with
  | .Sparse m => m.entries.reverse.map fun e => (UScalar.val (ty := .U32) e.1,UScalar.val (ty := .U32) e.2)
  | .Dense _ => []

/-- Bucket 0 and then bucket 1, each in the old order. -/
def SortedPositions : Option (List Nat) := value (bucket_order .alone (Array.make 3#usize [0#u32,0#u32,1#u32]).to_slice 2#u32) (·.val.map UScalar.val)

/-- The SysV hash is only there if a table needs it. -/
def NameHashes : Option (Nat × Nat) := value (name_hash (Array.make 2#usize [97#u8,0#u8]).to_slice true) fun h => (h.elf.val,h.gnu.val)

/-- The names `ab` and `b` in one string, and where each of them starts. -/
def JoinedNames : Option (List Nat × List Nat) :=
  value (suffixes.compact_ordered (.from [97#u8,98#u8,0#u8,98#u8,0#u8] (by simp; scalar_tac)) (Array.make 2#usize [0#u32,3#u32]).to_slice
    (Array.make 2#usize [0#u8,1#u8]).to_slice) fun r => (r.1.val.map UScalar.val,r.2.val.map fun o => UScalar.val (ty := .U32) o)

end ExportOrderCases
