import Bitmap

/-! Execute the extracted Rust on small boundary examples. The first
row ends exactly at a word boundary, the empty middle row owns no
words and the last row crosses into a partial word. -/
open Aeneas Aeneas.Std Result bitmap alloc.vec
namespace Wasm.MarkCases

def see {T : Type} (r : Result T) : Option T :=
  match r.match with
  | .ok v => some v
  | _ => none

abbrev Pair := Std.Usize × Std.Usize
def rows : Vec Pair := .from [(0#usize,64#usize),(1#usize,0#usize),(1#usize,66#usize)]
  (by simp only [List.length_cons,List.length_nil]; scalar_tac)
def words (low high : Std.U64) : Vec Std.U64 := .from [0#u64,low,high]
  (by simp only [List.length_cons,List.length_nil]; scalar_tac)
def started (low high : Std.U64) := see (Reachable.from_bits rows (words low high))
def update (low high : Std.U64) := (started low high).bind fun s =>
  see (s.insert (2#usize,64#usize))
def present (s : Option Reachable) (q : Pair) := s.bind fun t => see (t.contains q)
def count (s : Option Reachable) := s.bind fun t =>
  match t with
  | .Bits _ _ n => some n.val
  | _ => none
def result (low high : Std.U64) := (started low high).bind fun s =>
  (see s.into_sorted_positions).map fun out => out.val.map (fun p => (p.1.val,p.2.val))

def BitWeight := count (started 5#u64 3#u64)
def BitIndex := (update 1#u64 0#u64).map Prod.fst
def BitMask := present ((update 0#u64 0#u64).map Prod.snd) (2#usize,64#usize)
def BitUpdate := present ((update 0#u64 2#u64).map Prod.snd) (2#usize,65#usize)
def BitCount := count ((update 0#u64 0#u64).map Prod.snd)
def BitDuplicate := (update 0#u64 1#u64).map Prod.fst
def BitQuery := present (started 0#u64 1#u64) (2#usize,64#usize)
def BitEnd := present (started 1#u64 0#u64) (0#usize,64#usize)
def BitRow := present (started 1#u64 0#u64) (2#usize,0#usize)
def BitStart := result 0#u64 1#u64
def BitRange := result 0#u64 3#u64
def BitVisit := result 0#u64 2#u64
def BitSparse := result 4#u64 0#u64
def BitPeel := result 5#u64 0#u64
def BitFull := result 0#u64 2#u64
def BitBudget := (see (Reachable.audit_bits rows (words 4#u64 3#u64) 3#usize)).isSome

end Wasm.MarkCases
