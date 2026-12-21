import LinkKeyGathered

/-! Count just one shard in the permutation of collected labels.
The file order can interleave the shards and repeat the same name. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 2500000

private theorem after_shard (ss : List Shard) {i start : Nat} (lt : i < start) :
    (sequence start ss).filter (fun q => q.shard == i) = [] := by
  induction ss generalizing start with
  | nil => rfl
  | cons s ss ih =>
    have ne : (start == i) = false := by simp [Nat.ne_of_gt lt]
    rw [sequence,List.filter_append,ih (by omega)]
    simp [List.filter_map,Function.comp_def,ne]

theorem shard_count {ss : List Shard} {s : Shard} {i : Nat} (hit : ss[i]? = some s)
    (start : Nat) :
    ((sequence start ss).filter fun q => q.shard == start+i).length = s.size := by
  induction ss generalizing i start with
  | nil => simp at hit
  | cons x xs ih =>
    rw [sequence,List.filter_append]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
      subst x
      rw [Nat.add_zero,after_shard xs (Nat.lt_succ_self _)]
      simp [List.filter_map,Function.comp_def,Shard.items_length]
    | succ i =>
      have ne : (start == start+(i+1)) = false := by simp
      rw [List.getElem?_cons_succ] at hit
      have step := ih hit (start+1)
      rw [show start+1+i = start+(i+1) by omega] at step
      simp [List.filter_map,Function.comp_def,ne,step]

theorem shard_total {ss : List Shard} {s : Shard} {i : Nat} {qs : List Label}
    (perm : (sequence 0 ss).Perm qs) (hit : ss[i]? = some s) :
    (qs.filter fun q => q.shard == i).length = s.size := by
  rw [← (perm.filter (fun q => q.shard == i)).length_eq]
  simpa using shard_count hit 0

end LinkReference.Keys
