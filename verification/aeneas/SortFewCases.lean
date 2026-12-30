import BucketSort

/-! A job's keys 7, 3, 7, 9: its numbers and counts for them, the keys of two such jobs, their places among 3, 7 and 9, counts at those places, and what stands there. -/
open Aeneas Aeneas.Std Result bald_bucket_sort
namespace SortFewCases

def key : core.ops.function.Fn Unit Std.U64 Std.U64 := ⟨⟨⟨fun _ x => ok x⟩,fun f x => ok (x,f)⟩,fun _ x => ok x⟩

private def listed (r : Result (alloc.vec.Vec Std.Usize)) : List Nat :=
  match r.match with
  | .ok v => v.val.map (·.val)
  | _ => []

private def plain : core.marker.Copy Std.U64 := ⟨⟨ok,fun _ => ok⟩⟩

def few_ : List Nat :=
  let own := few.find plain core.cmp.OrdU64.eqInst key (.from [7#u64,3#u64,7#u64,9#u64] (by simp; scalar_tac)) ()
  let ranks : Slice Std.Usize := .from [1#usize,0#usize,2#usize] (by simp; scalar_tac)
  (match own.match with
    | .ok (some f) => f.plan.ids.val.map (·.val) ++ f.plan.cursors.val.map (·.val) ++
      match (few.distinct plain core.cmp.OrdU64 (.from [f,f] (by simp; scalar_tac))).match with
      | .ok v => v.val.map (·.val)
      | _ => []
    | _ => []) ++
  listed (few.ranks plain core.cmp.OrdU64 (.from [7#u64,3#u64,9#u64] (by simp; scalar_tac)) (.from [3#u64,7#u64,9#u64] (by simp; scalar_tac))) ++
  listed (few.spread (.from [2#usize,1#usize,1#usize] (by simp; scalar_tac)) ranks 3#usize) ++
  listed (few.gather (.from [10#usize,20#usize,30#usize] (by simp; scalar_tac)) ranks)

def FewCount := few_
def FewKeys := few_
def FewRank := few_
def FewSpread := few_
def FewOwn := few_

end SortFewCases
