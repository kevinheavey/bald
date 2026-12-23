import Straight
import RangeMerge
import MachoIncrRanges

/-! The merged ranges, the gaps between them and both membership tests, for any number of ranges. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_incr_ranges
open core.iter.traits.iterator
open RangeMerge PairSort
namespace RangeGaps

set_option linter.unusedSimpArgs false

def Holds (rows : List Range) (x : Nat) : Prop := ∃ r ∈ rows, Has x r

/-- What `new` makes: merged ranges without empty ones. -/
def Proper (rows : List Range) : Prop := (∀ r ∈ rows, r.1.val < r.2.val) ∧ rows.Pairwise Apart

theorem deref_val (v : alloc.vec.Vec Range) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]

theorem from_sorted_exact (v : alloc.vec.Vec Range) (order : v.val.Pairwise fun a b => a.1.val ≤ b.1.val)
    (full : ∀ r ∈ v.val, r.1.val < r.2.val) :
    ∃ out : Ranges, Ranges.from_sorted v = ok out ∧ Proper out.val ∧ ∀ x, Holds out.val x ↔ Holds v.val x := by
  obtain ⟨out,run,merged,fulls,has⟩ := compacted
    Ranges.from_sorted.closure.Insts.CoreOpsFunctionFnMutPairMut0PairU64U64Mut1PairU64U64Bool () (fun r o => by
      obtain ⟨a,b⟩ := r
      obtain ⟨c,d⟩ := o
      by_cases near : a.val ≤ d.val
      · have : ¬ a > d := Nat.not_lt.mpr near
        simp only [core.ops.function.FnMut.updatesFirst,Ranges.from_sorted.closure.Insts.CoreOpsFunctionFnMutPairMut0PairU64U64Mut1PairU64U64Bool.call_mut,
          uncurry,this,near,ite_true,ite_false,lift,bind_ok,bind_tc_ok]
      · have : a > d := Nat.not_le.mp near
        simp only [core.ops.function.FnMut.updatesFirst,Ranges.from_sorted.closure.Insts.CoreOpsFunctionFnMutPairMut0PairU64U64Mut1PairU64U64Bool.call_mut,
          uncurry,this,near,ite_true,ite_false,lift,bind_ok,bind_tc_ok]) v order fun r m => (full r m).le
  refine ⟨out,?_,⟨fulls full,merged.2⟩,has⟩
  rw [Ranges.from_sorted]
  exact (Straight.pass run _).trans rfl

/-- Any ranges, in any order, empty and reversed ones included. -/
theorem new_exact (ranges : Slice Range) :
    ∃ out : Ranges, Ranges.new ranges = ok out ∧ Proper out.val ∧ ∀ x, Holds out.val x ↔ Holds ranges.val x := by
  have rows := (Iterator.Yields.ofSlice ranges 0).copied (BuiltinCopy Range)
  rw [List.drop_zero] at rows
  have kept := rows.filter Ranges.new.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairU64U64Bool () (fun r => decide (r.1 < r.2)) fun r _ => by
    obtain ⟨a,b⟩ := r
    simp [core.cmp.impls.PartialOrdU64.lt,Ranges.new.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairU64U64Bool.call_mut,core.cmp.impls.PartialOrdShared.lt]
  obtain ⟨v,collect,isv⟩ := kept.collect ((List.length_filter_le _ _).trans ranges.property)
  obtain ⟨s,sort,perm,order⟩ := sorts (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64) pair_lt (alloc.vec.Vec.deref_mut v).1
  have perm : s.val.Perm (ranges.val.filter fun r => decide (r.1 < r.2)) := isv ▸ perm
  have full : ∀ r ∈ s.val, r.1.val < r.2.val := fun r m => of_decide_eq_true (List.mem_filter.mp (perm.mem_iff.mp m)).2
  obtain ⟨out,run,proper,has⟩ := from_sorted_exact ((alloc.vec.Vec.deref_mut v).2 s) order full
  refine ⟨out,?_,proper,fun x => (has x).trans ?_⟩
  · rw [Ranges.new]
    refine (Straight.pass (show core.slice.Slice.iter ranges = ok ⟨ranges,0⟩ from rfl) _).trans ?_
    refine (Straight.pass (show Iterator.copied.default _ (BuiltinCopy Range) _ (⟨ranges,0⟩ : core.slice.iter.Iter Range) = ok ⟨_⟩ from rfl) _).trans ?_
    refine (Straight.pass (show Iterator.filter.default _ _ _ _ = ok ⟨_,_⟩ from rfl) _).trans ?_
    refine (Straight.pass collect _).trans ?_
    simp only [lift,bind_ok,bind_tc_ok,uncurry]
    exact (Straight.pass sort _).trans run
  · change Holds s.val x ↔ _
    constructor
    · rintro ⟨r,m,h⟩; exact ⟨r,(List.mem_filter.mp (perm.mem_iff.mp m)).1,h⟩
    · rintro ⟨r,m,h⟩
      exact ⟨r,perm.mem_iff.mpr (List.mem_filter.mpr ⟨m,decide_eq_true (show r.1.val < r.2.val by have := h.1; have := h.2; omega)⟩),h⟩

/-- Where a test which holds first on a run stops. -/
theorem boundary (p : Range → Bool) (rows : List Range) (down : rows.Pairwise fun a b => p b = true → p a = true) :
    ∃ cut ≤ rows.length, (∀ i (h : i < rows.length), p rows[i] = decide (i < cut)) ∧ rows.dropWhile p = rows.drop cut := by
  induction rows with
  | nil => exact ⟨0,le_rfl,by simp,rfl⟩
  | cons r rows ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp down
    cases c : p r with
    | true =>
      obtain ⟨cut,within,split,left⟩ := ih rest
      refine ⟨cut + 1,by simp; omega,fun i h => ?_,by rw [List.dropWhile_cons,c]; exact left⟩
      cases i with
      | zero => simp [c]
      | succ i => simp only [List.getElem_cons_succ,split i (by simpa using h),Nat.add_lt_add_iff_right]
    | false =>
      refine ⟨0,Nat.zero_le _,fun i h => ?_,by rw [List.dropWhile_cons,c]; rfl⟩
      cases i with
      | zero => simp [c]
      | succ i =>
        have h' : i < rows.length := by simpa using h
        cases d : p rows[i] with
        | true => have := first _ (List.getElem_mem h') d; simp [c] at this
        | false => simp [d]

theorem between {rows : List Range} (proper : Proper rows) {i j : Nat} (hi : i < rows.length) (hj : j < rows.length) (lt : i < j) :
    rows[i].2.val < rows[j].1.val := List.pairwise_iff_getElem.mp proper.2 i j hi hj lt

theorem contains_exact (self : Ranges) (proper : Proper self.val) (address : Std.U64) :
    ∃ answer, Ranges.contains self address = ok answer ∧ (answer = true ↔ Holds self.val address.val) := by
  obtain ⟨cut,within,split,_⟩ := boundary (fun r => decide (r.1 <= address)) self.val
    (List.pairwise_iff_getElem.mpr fun i j hi hj lt h => by
      have := between proper hi hj lt; have := proper.1 _ (List.getElem_mem hi)
      have h : self.val[j].1.val ≤ address.val := of_decide_eq_true h
      exact decide_eq_true (show self.val[i].1.val ≤ address.val by omega))
  have ds := deref_val self
  obtain ⟨index,find,isi⟩ := Straight.result (core.slice.Slice.partition_point.spec
    Ranges.contains.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool (alloc.vec.Vec.deref self) address cut (by rw [ds]; exact within)
    (fun i h => by
      have := split i (by rw [ds] at h; exact h)
      simp only [ds]
      exact congrArg (fun d => ok (d,address)) this))
  rw [Ranges.contains]
  refine ⟨decide (∃ h : 0 < cut, address < (self.val[cut - 1]'(by omega)).2),(Straight.pass find _).trans ?_,?_⟩
  · by_cases pos : 0 < cut
    · have yes : index > 0#usize := by change 0 < index.val; omega
      obtain ⟨before,sub,wsub,isb⟩ := Straight.minusSize index 1#usize (by change 1 ≤ index.val; omega)
      have isb : before.val = cut - 1 := by rw [isb,isi]; rfl
      have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Range) self before = ok (self.val[cut - 1]'(by omega)) := by
        simp [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize,isb]
        rw [show self.slice.val = self.val from rfl,List.getElem?_eq_getElem (by omega)]
      simp only [yes,ite_true,sub,wsub,lift,get,bind_ok,bind_tc_ok,uncurry,pos,exists_true_left]
    · have no : ¬ index > 0#usize := by change ¬ 0 < index.val; omega
      simp only [no,ite_false,pos,IsEmpty.exists_iff,decide_false]
  · rw [decide_eq_true_eq]
    constructor
    · rintro ⟨pos,lt⟩
      have hc : cut - 1 < self.val.length := by omega
      refine ⟨_,List.getElem_mem hc,?_,lt⟩
      have := split (cut - 1) hc
      rw [decide_eq_true (show cut - 1 < cut by omega)] at this
      exact of_decide_eq_true this
    · rintro ⟨r,m,from_,to_⟩
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
      have here := split j hj
      rw [decide_eq_true (show self.val[j].1 <= address from from_)] at here
      have here : j < cut := of_decide_eq_true here.symm
      refine ⟨by omega,?_⟩
      have hc : cut - 1 < self.val.length := by omega
      rcases Nat.lt_or_eq_of_le (show j ≤ cut - 1 by omega) with lt | rfl
      · exfalso
        have := between proper hj hc lt
        have start := split (cut - 1) hc
        rw [decide_eq_true (show cut - 1 < cut by omega)] at start
        have start : self.val[cut - 1].1.val ≤ address.val := of_decide_eq_true start
        omega
      · exact to_

abbrev least := core.cmp.impls.OrdU64.min
abbrev most := core.cmp.impls.OrdU64.max

theorem least_val (a b : Std.U64) : (least a b).val = min a.val b.val := by simp
theorem most_val (a b : Std.U64) : (most a b).val = max a.val b.val := by simp

/-- What is left of `cursor..stop` between the rows. -/
def cuts (stop cursor : Std.U64) : List Range → List Range
  | [] => []
  | (a,b) :: rows =>
    if cursor < least a stop then (cursor,least a stop) :: cuts stop (least (most cursor b) stop) rows
    else cuts stop (least (most cursor b) stop) rows

/-- One step of the callback of `filter_map`, which keeps the cursor and the end. -/
def part (state : Std.U64 × Std.U64) (r : Range) : Option Range × (Std.U64 × Std.U64) :=
  (if state.1 < least r.1 state.2 then some (state.1,least r.1 state.2) else none,(least (most state.1 r.2) state.2,state.2))

theorem parts_cuts (stop cursor : Std.U64) (rows : List Range) : Iterator.Yields.picks part (cursor,stop) rows = cuts stop cursor rows := by
  induction rows generalizing cursor with
  | nil => rfl
  | cons r rows ih =>
    obtain ⟨a,b⟩ := r
    rw [cuts,Iterator.Yields.picks,part]
    by_cases c : cursor < least a stop
    · simp only [c,ite_true,ih]
    · simp only [c,ite_false,ih]

theorem cuts_cover (stop cursor : Std.U64) (rows : List Range) (whole : ∀ r ∈ rows, r.1.val ≤ r.2.val)
    (order : rows.Pairwise fun p q => p.1.val ≤ q.1.val) (x : Nat) :
    Holds (cuts stop cursor (rows ++ [(stop,stop)])) x ↔ cursor.val ≤ x ∧ x < stop.val ∧ ¬ Holds rows x := by
  have head (cursor a b : Std.U64) (rest : List Range) : Holds (cuts stop cursor ((a,b) :: rest)) x ↔
      (cursor.val ≤ x ∧ x < min a.val stop.val) ∨ Holds (cuts stop (least (most cursor b) stop) rest) x := by
    rw [cuts]
    split <;> rename_i c <;> have c : _ := c <;> rw [UScalar.lt_equiv,least_val] at c
    · simp only [Holds,List.mem_cons,exists_eq_or_imp,Has,least_val]
    · constructor
      · exact .inr
      · rintro (h | h)
        · omega
        · exact h
  induction rows generalizing cursor with
  | nil =>
    rw [List.nil_append,head]
    simp only [cuts,Holds,List.not_mem_nil,false_and,exists_false,or_false,not_false_iff,and_true]
    omega
  | cons r rows ih =>
    obtain ⟨a,b⟩ := r
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    have ab := whole (a,b) (by simp)
    have next := ih (least (most cursor b) stop) (fun r m => whole r (List.mem_cons_of_mem _ m)) rest
    rw [List.cons_append,head]
    refine (or_congr_right next).trans ?_
    simp only [least_val,most_val]
    have here : Holds ((a,b) :: rows) x ↔ (a.val ≤ x ∧ x < b.val) ∨ Holds rows x := by simp only [Holds,List.mem_cons,exists_eq_or_imp,Has]
    have later : Holds rows x → a.val ≤ x := fun ⟨r,m,h⟩ => (first r m).trans h.1
    rw [here]
    by_cases h : Holds rows x
    · have := later h; simp only [h,or_true,not_true,and_false,or_false,iff_false]; omega
    · simp only [h,or_false,not_false_iff,and_true]
      simp only at ab
      omega

/-- The parts follow each other from `low` on, end by `stop`, and none is empty. -/
def Ordered (stop : Nat) : Nat → List Range → Prop
  | _, [] => True
  | low, r :: rs => low ≤ r.1.val ∧ r.1.val < r.2.val ∧ r.2.val ≤ stop ∧ Ordered stop r.2.val rs

theorem cuts_ordered (stop cursor : Std.U64) (rows : List Range) (whole : ∀ r ∈ rows, r.1.val ≤ r.2.val) (low : Nat) (le : low ≤ cursor.val ∨ stop.val ≤ cursor.val) :
    Ordered stop.val low (cuts stop cursor rows) := by
  induction rows generalizing cursor low with
  | nil => trivial
  | cons r rows ih =>
    obtain ⟨a,b⟩ := r
    have ab := whole (a,b) (by simp)
    have others : ∀ r ∈ rows, r.1.val ≤ r.2.val := fun r m => whole r (List.mem_cons_of_mem _ m)
    simp only at ab
    rw [cuts]
    split <;> rename_i c <;> rw [UScalar.lt_equiv,least_val] at c
    · refine ⟨by simp only; omega,by simp only [least_val]; omega,by simp only [least_val]; omega,ih _ others _ ?_⟩
      simp only [least_val,most_val]; omega
    · refine ih _ others _ ?_
      simp only [least_val,most_val]; omega

theorem early (stop : Std.U64) (rows : List Range) (order : rows.Pairwise fun p q => p.1.val ≤ q.1.val) {r : Range} (m : r ∈ rows)
    (lt : r.1.val < stop.val) : r ∈ rows.takeWhile fun r => decide (r.1 < stop) := by
  induction rows with
  | nil => simp at m
  | cons a rows ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    have here : a.1 < stop := by
      change a.1.val < stop.val
      rcases List.mem_cons.mp m with rfl | m
      · exact lt
      · have := first r m; omega
    rw [List.takeWhile_cons,ite_eq_left (decide_eq_true here)]
    rcases List.mem_cons.mp m with rfl | m
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih rest m)

/-- The gaps are in order, disjoint and never empty, and cover exactly the bytes of `lo..hi` which no range holds. -/
theorem gaps_exact (self : Ranges) (proper : Proper self.val) (lo hi : Std.U64) :
    ∃ it parts, Ranges.gaps self lo hi = ok it ∧
      (IteratorFilterMap (IteratorChain (IteratorTakeWhile (IteratorCopied (IteratorSliceIter Range) (BuiltinCopy Range))
        Ranges.gaps.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairU64U64Bool) (IteratorOnce Range))
        Ranges.gaps.closure_2.Insts.CoreOpsFunctionFnMutTuplePairU64U64OptionPairU64U64).Yields it parts ∧
      Ordered hi.val lo.val parts ∧ ∀ x, Holds parts x ↔ lo.val ≤ x ∧ x < hi.val ∧ ¬ Holds self.val x := by
  obtain ⟨cut,within,split,rest⟩ := boundary (fun r => decide (r.2 <= lo)) self.val
    (List.pairwise_iff_getElem.mpr fun i j hi hj lt h => by
      have := between proper hi hj lt; have := proper.1 _ (List.getElem_mem hj)
      have h : self.val[j].2.val ≤ lo.val := of_decide_eq_true h
      exact decide_eq_true (show self.val[i].2.val ≤ lo.val by omega))
  have ds := deref_val self
  have as_slice : alloc.vec.Vec.deref self = self.slice := (Slice.eq_iff _ _).mpr ds
  obtain ⟨index,find,isi⟩ := Straight.result (core.slice.Slice.partition_point.spec
    Ranges.gaps.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool (alloc.vec.Vec.deref self) lo cut (by rw [ds]; exact within)
    (fun i h => by
      have := split i (by rw [ds] at h; exact h)
      simp only [ds]
      exact congrArg (fun d => ok (d,lo)) this))
  have opened : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Range) self ⟨index⟩ = ok ((alloc.vec.Vec.deref self).drop index) := by
    change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = _
    have : index.val ≤ (alloc.vec.Vec.deref self).length := by change index.val ≤ (alloc.vec.Vec.deref self).val.length; rw [ds]; omega
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
    rw [as_slice] at this ⊢
    exact ite_eq_left this
  have left := (Iterator.Yields.ofSlice ((alloc.vec.Vec.deref self).drop index) 0).copied (BuiltinCopy Range)
  rw [List.drop_zero,show ((alloc.vec.Vec.deref self).drop index).val = (alloc.vec.Vec.deref self).val.drop cut by simp [Slice.drop,isi],ds,← rest] at left
  have parts := Iterator.Yields.filterMapState ((left.takeWhile Ranges.gaps.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairU64U64Bool hi
    (fun r => decide (r.1 < hi)) fun _ _ => rfl).chain (Iterator.Yields.once (hi,hi)))
    Ranges.gaps.closure_2.Insts.CoreOpsFunctionFnMutTuplePairU64U64OptionPairU64U64 part (fun f x _ => by
      obtain ⟨a,b⟩ := x
      simp only [Ranges.gaps.closure_2.Insts.CoreOpsFunctionFnMutTuplePairU64U64OptionPairU64U64.call_mut,uncurry,lift,
        core.bool.Bool.then_some,bind_ok,bind_tc_ok,decide_eq_true_eq]
      rfl) (lo,hi)
  replace parts := Eq.mp (congrArg (Iterator.Yields _ _) (parts_cuts hi lo _)) parts
  let near := (self.val.dropWhile fun r => decide (r.2 <= lo)).takeWhile fun r => decide (r.1 < hi)
  have sub : near.Sublist self.val := (List.takeWhile_sublist _).trans (List.dropWhile_sublist _)
  have whole : ∀ r ∈ near, r.1.val ≤ r.2.val := fun r m => (proper.1 r (sub.subset m)).le
  have starts {rows : List Range} (sub : rows.Sublist self.val) : rows.Pairwise fun p q => p.1.val ≤ q.1.val :=
    (List.Pairwise.sublist sub proper.2).imp_of_mem fun {p q} mp _ h => by
      have := proper.1 p (sub.subset mp); simp only [Apart] at h; omega
  have order := starts sub
  refine ⟨_,_,?_,parts,?_,fun x => ?_⟩
  · rw [Ranges.gaps]
    refine (Straight.pass find _).trans ?_
    refine (Straight.pass opened _).trans ?_
    refine (Straight.pass (show core.slice.Slice.iter ((alloc.vec.Vec.deref self).drop index) = ok ⟨(alloc.vec.Vec.deref self).drop index,0⟩ from rfl) _).trans ?_
    refine (Straight.pass (show Iterator.copied.default _ (BuiltinCopy Range) _ _ = ok ⟨_⟩ from rfl) _).trans ?_
    refine (Straight.pass (show Iterator.take_while.trait_default _ _ _ hi = ok ⟨_,false,hi⟩ from rfl) _).trans ?_
    refine (Straight.pass (show core.iter.sources.once.make (hi,hi) = ok ⟨some (hi,hi)⟩ from rfl) _).trans ?_
    simp only [Iterator.chain.default,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok,bind_tc_ok]
    rfl
  · refine cuts_ordered hi lo _ ?_ lo.val (.inl le_rfl)
    intro r m
    rcases List.mem_append.mp m with m | m
    · exact whole r m
    · rw [List.mem_singleton.mp m]
  · rw [show _ ++ [(hi,hi)] = near ++ [(hi,hi)] from rfl,cuts_cover hi lo near whole order x]
    refine and_congr_right fun above => and_congr_right fun below_ => not_congr ⟨fun ⟨r,m,h⟩ => ⟨r,sub.subset m,h⟩,fun ⟨r,m,h⟩ => ⟨r,?_,h⟩⟩
    have tail : r ∈ self.val.dropWhile fun r => decide (r.2 <= lo) := by
      rw [← List.takeWhile_append_dropWhile (p := fun r : Range => decide (r.2 <= lo)) (l := self.val)] at m
      rcases List.mem_append.mp m with m | m
      · have : r.2.val ≤ lo.val := of_decide_eq_true (List.all_eq_true.mp List.all_takeWhile r m)
        have := h.2; omega
      · exact m
    exact early hi _ (starts (List.dropWhile_sublist _)) tail (by have := h.1; omega)

theorem row_get (rows : alloc.vec.Vec Range) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Range) (alloc.vec.Vec.deref rows) i = ok rows.val[i.val]? := by
  have : (alloc.vec.Vec.deref rows).val = rows.val := deref_val rows
  simp only [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,this]

/-- The walk skips the ranges which end by `address`. -/
theorem walk_exact (self : Ranges) (address : Std.U64) (i : Std.Usize)
    (behind : ∀ j (h : j < self.val.length), j < i.val → self.val[j].2.val ≤ address.val) :
    ∃ at_, Ranges.ascending.closure.Insts.CoreOpsFunctionFnMutTupleU64Bool.call_mut_loop self i address = ok (self,at_) ∧
      (∀ j (h : j < self.val.length), j < at_.val → self.val[j].2.val ≤ address.val) ∧
      ∀ h : at_.val < self.val.length, address.val < self.val[at_.val].2.val := by
  have cap : self.val.length ≤ Std.Usize.max := self.property
  generalize left : self.val.length - i.val = n
  induction n generalizing i with
  | zero =>
    refine ⟨i,?_,behind,fun h => by omega⟩
    have body : Ranges.ascending.closure.Insts.CoreOpsFunctionFnMutTupleU64Bool.call_mut_loop.body address self i = ok (done (self,i)) := by
      rw [Ranges.ascending.closure.Insts.CoreOpsFunctionFnMutTupleU64Bool.call_mut_loop.body]
      refine (Straight.pass (row_get self i) _).trans ?_
      simp only [List.getElem?_eq_none (show self.val.length ≤ i.val by omega),core.option.Option.is_some_and,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    rw [Ranges.ascending.closure.Insts.CoreOpsFunctionFnMutTupleU64Bool.call_mut_loop,loop.eq_1]
    simp only [body,bind_ok,bind_tc_ok]
  | succ n ih =>
    have here : i.val < self.val.length := by omega
    by_cases c : self.val[i.val].2 <= address
    · obtain ⟨next,add,wadd,isn⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; omega)
      have isn : next.val = i.val + 1 := isn
      obtain ⟨at_,run,rest⟩ := ih next (fun j h lt => by
        rcases Nat.lt_or_eq_of_le (show j ≤ i.val by omega) with lt | rfl
        · exact behind j h lt
        · exact c) (by omega)
      refine ⟨at_,?_,rest⟩
      have body : Ranges.ascending.closure.Insts.CoreOpsFunctionFnMutTupleU64Bool.call_mut_loop.body address self i = ok (cont (self,next)) := by
        rw [Ranges.ascending.closure.Insts.CoreOpsFunctionFnMutTupleU64Bool.call_mut_loop.body]
        refine (Straight.pass (row_get self i) _).trans ?_
        simp only [List.getElem?_eq_getElem here,core.option.Option.is_some_and,
          Ranges.ascending.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2PairU64U64Bool.call_once,uncurry,c,decide_true,bind_ok,bind_tc_ok,ite_true,add,wadd,lift]
      rw [← run,Ranges.ascending.closure.Insts.CoreOpsFunctionFnMutTupleU64Bool.call_mut_loop,loop.eq_1]
      simp only [body,bind_ok,bind_tc_ok]
      rfl
    · refine ⟨i,?_,behind,fun _ => Nat.not_le.mp c⟩
      have body : Ranges.ascending.closure.Insts.CoreOpsFunctionFnMutTupleU64Bool.call_mut_loop.body address self i = ok (done (self,i)) := by
        rw [Ranges.ascending.closure.Insts.CoreOpsFunctionFnMutTupleU64Bool.call_mut_loop.body]
        refine (Straight.pass (row_get self i) _).trans ?_
        simp only [List.getElem?_eq_getElem here,core.option.Option.is_some_and,
          Ranges.ascending.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2PairU64U64Bool.call_once,uncurry,c,decide_false,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
      rw [Ranges.ascending.closure.Insts.CoreOpsFunctionFnMutTupleU64Bool.call_mut_loop,loop.eq_1]
      simp only [body,bind_ok,bind_tc_ok]

/-- Each question answers as `contains` does, and a later one may ask for any address from there on. -/
theorem ascending_exact (self : Ranges) (proper : Proper self.val) (address : Std.U64) (i : Std.Usize)
    (behind : ∀ j (h : j < self.val.length), j < i.val → self.val[j].2.val ≤ address.val) :
    ∃ answer at_, Ranges.ascending.closure.Insts.CoreOpsFunctionFnMutTupleU64Bool.call_mut (self,i) address = ok (answer,(self,at_)) ∧
      (answer = true ↔ Holds self.val address.val) ∧
      ∀ later : Nat, address.val ≤ later → ∀ j (h : j < self.val.length), j < at_.val → self.val[j].2.val ≤ later := by
  obtain ⟨at_,run,before,after⟩ := walk_exact self address i behind
  refine ⟨decide (∃ h : at_.val < self.val.length, self.val[at_.val].1 <= address),at_,?_,?_,fun later le j h lt => (before j h lt).trans le⟩
  · unfold Ranges.ascending.closure.Insts.CoreOpsFunctionFnMutTupleU64Bool.call_mut
    refine (Straight.pass run _).trans ?_
    refine (Straight.pass (row_get self at_) _).trans ?_
    by_cases h : at_.val < self.val.length
    · simp only [List.getElem?_eq_getElem h,h,exists_true_left,core.option.Option.is_some_and,
        Ranges.ascending.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2PairU64U64Bool.call_once,uncurry,bind_ok,bind_tc_ok]
      rfl
    · simp only [List.getElem?_eq_none (Nat.not_lt.mp h),h,IsEmpty.exists_iff,decide_false,core.option.Option.is_some_and,bind_ok,bind_tc_ok]
      rfl
  · rw [decide_eq_true_eq]
    constructor
    · rintro ⟨h,le⟩; exact ⟨_,List.getElem_mem h,le,after h⟩
    · rintro ⟨r,m,from_,to_⟩
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
      have := before j hj
      have low : at_.val ≤ j := by omega
      have h : at_.val < self.val.length := by omega
      refine ⟨h,show self.val[at_.val].1.val ≤ address.val from ?_⟩
      rcases Nat.lt_or_eq_of_le low with lt | eq
      · have := between proper h hj lt; have := proper.1 _ (List.getElem_mem h); omega
      · simp only [eq]; exact from_

#print axioms ascending_exact
#print axioms new_exact
#print axioms contains_exact
#print axioms gaps_exact
end RangeGaps
