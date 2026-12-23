import Straight
import RangeMerge
import OutputPrepareRanges

/-! The nested ranges own exactly the bytes of the given ones, for any number of ranges. -/
open Aeneas Aeneas.Std Result bald_output_prepare_ranges
open core.iter.traits.iterator
open RangeMerge PairSort
namespace RangeNested

set_option linter.unusedSimpArgs false

theorem coalesce_exact (ranges : alloc.vec.Vec Range) (whole : ∀ r ∈ ranges.val, r.1.val ≤ r.2.val) :
    ∃ out, nested.coalesce ranges = ok out ∧ Merged out.val ∧ ∀ x, (∃ r ∈ out.val, Has x r) ↔ ∃ r ∈ ranges.val, Has x r := by
  rw [nested.coalesce]
  by_cases many : ranges.val.length ≤ 1
  · have many' : ¬ 1 < ranges.val.length := by omega
    refine ⟨ranges,?_,⟨whole,?_⟩,fun x => Iff.rfl⟩
    · have : ¬ alloc.vec.Vec.len ranges > 1#usize := by
        change ¬ 1 < (alloc.vec.Vec.len ranges).val
        rw [alloc.vec.Vec.len_val]; exact many'
      exact ite_eq_right this
    · match h : ranges.val with
      | [] => exact .nil
      | [r] => simp
      | _ :: _ :: _ => rw [h] at many; simp at many
  · have many' : 1 < ranges.val.length := by omega
    have : alloc.vec.Vec.len ranges > 1#usize := by
      change 1 < (alloc.vec.Vec.len ranges).val
      rw [alloc.vec.Vec.len_val]; exact many'
    obtain ⟨s,sort,perm,order⟩ := sorts (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64) pair_lt_default (alloc.vec.Vec.deref_mut ranges).1
    have perm : s.val.Perm ranges.val := perm
    obtain ⟨out,run,merged,_,has⟩ := compacted
      nested.coalesce.closure.Insts.CoreOpsFunctionFnMutPairMut0PairU64U64Mut1PairU64U64Bool () (fun r o => by
        obtain ⟨a,b⟩ := r
        obtain ⟨c,d⟩ := o
        by_cases near : a.val ≤ d.val
        · have : a <= d := near
          simp only [core.ops.function.FnMut.updatesFirst,nested.coalesce.closure.Insts.CoreOpsFunctionFnMutPairMut0PairU64U64Mut1PairU64U64Bool.call_mut,
            uncurry,this,near,ite_true,lift,bind_ok,bind_tc_ok]
        · have : ¬ a <= d := near
          simp only [core.ops.function.FnMut.updatesFirst,nested.coalesce.closure.Insts.CoreOpsFunctionFnMutPairMut0PairU64U64Mut1PairU64U64Bool.call_mut,
            uncurry,this,near,ite_false,bind_ok,bind_tc_ok]) ((alloc.vec.Vec.deref_mut ranges).2 s) order fun r m => whole r (perm.mem_iff.mp m)
    refine ⟨out,?_,merged,fun x => (has x).trans ?_⟩
    · refine (ite_eq_left this).trans ?_
      simp only [lift,bind_ok,bind_tc_ok,uncurry]
      exact (Straight.pass sort _).trans run
    · change (∃ r ∈ s.val, Has x r) ↔ _
      simp only [perm.mem_iff]

/-- `new` refuses a reversed range. Otherwise the ranges are in order, with a gap between any two, as `uncovered` needs
(`RangeCuts.uncovered_bytes`). -/
theorem new_exact (ranges : alloc.vec.Vec Range) :
    ((∃ r ∈ ranges.val, r.2.val < r.1.val) ∧ nested.NestedRanges.new ranges = ok none) ∨
    ((∀ r ∈ ranges.val, r.1.val ≤ r.2.val) ∧ ∃ out : nested.NestedRanges, nested.NestedRanges.new ranges = ok (some out) ∧
      (∀ r ∈ out.val, r.1.val ≤ r.2.val) ∧ out.val.Pairwise (fun p q => p.2.val < q.1.val) ∧
      ∀ x, (∃ r ∈ out.val, Has x r) ↔ ∃ r ∈ ranges.val, Has x r) := by
  have ds : (alloc.vec.Vec.deref ranges).val = ranges.val := by simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]
  have rows := Iterator.Yields.ofSlice (alloc.vec.Vec.deref ranges) 0
  rw [List.drop_zero,ds] at rows
  obtain ⟨j,ask,_⟩ := rows.find nested.NestedRanges.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU64U64Bool.negate ()
    (fun r => !decide (r.1 <= r.2)) fun r _ => by
      obtain ⟨a,b⟩ := r
      simp [core.ops.function.FnMut.negate,nested.NestedRanges.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU64U64Bool.call_mut]
  have all : core.slice.iter.IteratorSliceIter.all nested.NestedRanges.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU64U64Bool
      ⟨alloc.vec.Vec.deref ranges,0⟩ () = ok ((ranges.val.find? fun r => !decide (r.1 <= r.2)).isNone,j) := by
    rw [core.slice.iter.IteratorSliceIter.all,Iterator.all.default]
    exact (Straight.pass ask _).trans rfl
  have open_ (b : Bool) (h : (ranges.val.find? fun r => !decide (r.1 <= r.2)).isNone = b) : nested.NestedRanges.new ranges =
      core.bool.Bool.then nested.NestedRanges.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleNestedRanges b ranges := by
    rw [nested.NestedRanges.new]
    refine (Straight.pass (show core.slice.Slice.iter (alloc.vec.Vec.deref ranges) = ok ⟨alloc.vec.Vec.deref ranges,0⟩ from rfl) _).trans ?_
    rw [h] at all
    exact Straight.pass all _
  cases b : (ranges.val.find? fun r => !decide (r.1 <= r.2)).isNone with
  | false =>
    refine .inl ⟨?_,(open_ _ b).trans rfl⟩
    cases f : ranges.val.find? fun r => !decide (r.1 <= r.2) with
    | none => rw [f] at b; simp at b
    | some r =>
      have := List.find?_some f
      exact ⟨r,List.mem_of_find?_eq_some f,by
        have : ¬ r.1 <= r.2 := by simpa using this
        exact Nat.not_le.mp this⟩
  | true =>
    have whole : ∀ r ∈ ranges.val, r.1.val ≤ r.2.val := fun r m => by
      have := List.find?_eq_none.mp (Option.isNone_iff_eq_none.mp b) r m
      have : r.1 <= r.2 := by simpa using this
      exact this
    obtain ⟨out,run,merged,has⟩ := coalesce_exact ranges whole
    refine .inr ⟨whole,out,(open_ _ b).trans ?_,merged.1,merged.2,has⟩
    simp only [core.bool.Bool.then,nested.NestedRanges.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleNestedRanges.call_once,ite_true]
    simp only [run,bind_ok,bind_tc_ok]

#print axioms new_exact
end RangeNested
