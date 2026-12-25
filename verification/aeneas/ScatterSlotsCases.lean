import BucketSort

/-! Two chunks of two items in two buckets: the start of each bucket, then the slot of each item. -/
open Aeneas Aeneas.Std Result bald_bucket_sort
namespace ScatterSlotsCases

def step (state : Result (List Std.Usize × Slice Std.Usize)) (id : Std.Usize) : Result (List Std.Usize × Slice Std.Usize) := do
  let (out,cursors) ← state
  let (at_,cursors) ← advance cursors id
  ok (out ++ [at_],cursors)

def walk (cursors : Slice Std.Usize) (ids : List Std.Usize) : Result (List Std.Usize × Slice Std.Usize) :=
  ids.foldl step (ok ([],cursors))

def zero : Slice Std.Usize := .from [0#usize,0#usize] (by simp; scalar_tac)

def scatter (a b : List Std.Usize) : Result (List Std.Usize) := do
  let (_,x) ← walk zero a
  let (_,y) ← walk zero b
  let plans : Slice (Plan Unit) := .from [⟨⟨x⟩,.new Unit⟩,⟨⟨y⟩,.new Unit⟩] (by simp; scalar_tac)
  let ((starts,placed),_) ← prefixes plans 2#usize
  match placed.val with
  | [p,q] =>
    let (first,_) ← walk p.cursors.slice a
    let (second,_) ← walk q.cursors.slice b
    ok (starts.val ++ first ++ second)
  | _ => fail .panic

def slots : List Nat :=
  match (scatter [1#usize,0#usize] [0#usize,1#usize]).match with
  | .ok xs => xs.map (·.val)
  | _ => []

def ScatterStep := slots
def ScatterRow := slots
def ScatterSum := slots
def ScatterCount := slots

/-! Six numbers in ranges by their high bits, which gives them in order. -/

def key : core.ops.function.Fn Unit Std.U64 Std.U64 := ⟨⟨⟨fun _ x => ok x⟩,fun f x => ok (x,f)⟩,fun _ x => ok x⟩

def sorted : List Nat :=
  match (serial_ranges core.cmp.OrdU64 ⟨⟨ok,fun _ => ok⟩⟩ key (.from [5000#u64,3#u64,2000#u64,1#u64,4000#u64,2#u64] (by simp; scalar_tac)) ()).match with
  | .ok (some v) => v.val.map (·.val)
  | _ => []

def SortRanges := sorted
def SortStarts := sorted

/-- The bucket of 7 between splitters at 5 and 9. -/
def SortBucket : Option Nat :=
  match (bucket_of (.from [5#u64,9#u64] (by simp; scalar_tac)) 7#u64).match with
  | .ok n => some n.val
  | _ => none

/-- Two buckets of two and three items. -/
def SortCuts : List (List Nat) :=
  match (ranges (.from [1#u64,2#u64,3#u64,4#u64,5#u64] (by simp; scalar_tac)) (.from [0#usize,2#usize,5#usize] (by simp; scalar_tac)) 2#usize).match with
  | .ok (v,_) => v.val.map fun s => s.val.map (·.val)
  | _ => []

end ScatterSlotsCases
