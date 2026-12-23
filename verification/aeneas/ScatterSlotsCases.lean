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

end ScatterSlotsCases
