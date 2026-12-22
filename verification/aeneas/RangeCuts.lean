import Straight
import OutputPrepareRanges

/-! The clearing passes give their callback exactly the bytes that no writer owns, for any number of ranges. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_prepare_ranges
open core.iter.traits.iterator
namespace RangeCuts

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Range := Std.U64 × Std.U64
abbrev Sink (T : Type) := core.ops.function.FnMut T Range Unit

def Has (x : Nat) (r : Range) : Prop := r.1.val ≤ x ∧ x < r.2.val

/-- Call the callback on each range in turn. -/
def run {T : Type} (sink : Sink T) : T → List Range → Result T
  | e, [] => ok e
  | e, r :: rs => do
    let (_,e) ← sink.call_mut e r
    run sink e rs

theorem join {A B C : Type} (x : Result A) (f : A → Result B) (g : B → Result C) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := bind_assoc_eq x f g

theorem run_append {T : Type} (sink : Sink T) (e : T) (xs ys : List Range) :
    run sink e (xs ++ ys) = (run sink e xs >>= fun e => run sink e ys) := by
  induction xs generalizing e with
  | nil => simp only [List.nil_append,run,bind_ok,bind_tc_ok]
  | cons a xs ih =>
    simp only [List.cons_append,run]
    refine Eq.trans ?_ (join _ _ _).symm
    congr 1
    funext ⟨_,e⟩
    exact ih e

abbrev upto := core.cmp.impls.OrdU64.max

/-- What is left of `start..stop` between the rows. -/
def cuts (stop start : Std.U64) : List Range → List Range
  | [] => if start < stop then [(start,stop)] else []
  | (a,b) :: rows =>
    if a < stop then (if a > start then [(start,a)] else []) ++ cuts stop (upto start b) rows
    else if start < stop then [(start,stop)] else []

theorem lt_val (a b : Std.U64) : (a < b) = (a.val < b.val) := rfl
theorem gt_val (a b : Std.U64) : (a > b) = (b.val < a.val) := rfl
theorem ge_val (a b : Std.U64) : (a >= b) = (b.val ≤ a.val) := rfl
theorem le_val (a b : Std.U64) : (a <= b) = (a.val ≤ b.val) := rfl
theorem upto_val (a b : Std.U64) : (upto a b).val = max a.val b.val := by simp

theorem cuts_none (stop start : Std.U64) (h : stop.val ≤ start.val) (rows : List Range) : cuts stop start rows = [] := by
  induction rows generalizing start with
  | nil => simp only [cuts,lt_val]; rw [ite_eq_right (by omega)]
  | cons r rows ih =>
    obtain ⟨a,b⟩ := r
    simp only [cuts,lt_val,gt_val]
    rw [ih (upto start b) (by rw [upto_val]; omega)]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- The cuts cover exactly the bytes in `start..stop` that no row covers. -/
theorem cuts_cover (stop start : Std.U64) (rows : List Range) (sorted : rows.Pairwise fun p q => p.1.val ≤ q.1.val) (x : Nat) :
    (∃ r ∈ cuts stop start rows, Has x r) ↔ start.val ≤ x ∧ x < stop.val ∧ ∀ r ∈ rows, ¬ Has x r := by
  have whole (s : Std.U64) : (∃ r ∈ (if s < stop then [(s,stop)] else []), Has x r) ↔ s.val ≤ x ∧ x < stop.val := by
    simp only [lt_val]
    split_ifs
    · simp [Has]
    · simp; omega
  induction rows generalizing start with
  | nil => rw [cuts,whole]; simp
  | cons r rows ih =>
    obtain ⟨a,b⟩ := r
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp sorted
    rw [cuts]
    by_cases c : a < stop
    · have c' : a.val < stop.val := c
      rw [ite_eq_left c]
      simp only [List.mem_append,or_and_right,exists_or,ih _ sorted,upto_val,List.forall_mem_cons]
      have head : (∃ r ∈ (if a > start then [(start,a)] else []), Has x r) ↔ start.val ≤ x ∧ x < a.val := by
        simp only [gt_val]
        split_ifs
        · simp [Has]
        · simp; omega
      rw [head]
      constructor
      · rintro (⟨p,q⟩ | ⟨p,q,r⟩)
        · refine ⟨p,by omega,fun h => by have := h.1; simp at this; omega,fun r m h => ?_⟩
          have k := first r m; have l := h.1; simp only at k; omega
        · exact ⟨by omega,q,fun h => by have := h.2; simp at this; omega,r⟩
      · rintro ⟨p,q,r,t⟩
        by_cases d : x < a.val
        · exact .inl ⟨p,d⟩
        · refine .inr ⟨?_,q,t⟩
          have : ¬ x < b.val := fun h => r ⟨by simp; omega,h⟩
          omega
    · have c' : ¬ a.val < stop.val := c
      rw [ite_eq_right c,whole]
      constructor
      · rintro ⟨p,q⟩
        refine ⟨p,q,fun r m h => ?_⟩
        have := h.1
        rcases List.mem_cons.mp m with rfl | m
        · simp at this; omega
        · have := first r m; simp at *; omega
      · rintro ⟨p,q,_⟩; exact ⟨p,q⟩

/-- Ranges follow each other without empty ones, from `low` on. -/
def Ordered : Nat → List Range → Prop
  | _, [] => True
  | low, r :: rs => low ≤ r.1.val ∧ r.1.val < r.2.val ∧ Ordered r.2.val rs

theorem Ordered.append {low : Nat} {xs ys : List Range} (h : Ordered low xs) (mid : Nat) (le : low ≤ mid)
    (ends : ∀ r ∈ xs, r.2.val ≤ mid) (k : Ordered mid ys) : Ordered low (xs ++ ys) := by
  induction xs generalizing low with
  | nil => cases ys with
    | nil => trivial
    | cons b ys => exact ⟨by have := k.1; omega,k.2⟩
  | cons a xs ih =>
    exact ⟨h.1,h.2.1,ih h.2.2 (ends a (by simp)) fun r m => ends r (by simp [m])⟩

theorem cuts_ordered (stop start : Std.U64) (rows : List Range) (valid : ∀ r ∈ rows, r.1.val ≤ r.2.val) :
    Ordered start.val (cuts stop start rows) ∧ ∀ r ∈ cuts stop start rows, r.2.val ≤ stop.val := by
  have whole (s : Std.U64) : Ordered s.val (if s < stop then [(s,stop)] else []) ∧
      ∀ r ∈ (if s < stop then [(s,stop)] else []), r.2.val ≤ stop.val := by
    simp only [lt_val]
    split_ifs
    · simp [Ordered]; omega
    · simp [Ordered]
  induction rows generalizing start with
  | nil => exact whole start
  | cons r rows ih =>
    obtain ⟨a,b⟩ := r
    have ab := valid (a,b) (by simp)
    obtain ⟨order,ends⟩ := ih (upto start b) fun r m => valid r (by simp [m])
    rw [upto_val] at order
    rw [cuts]
    by_cases c : a < stop
    · have c' : a.val < stop.val := c
      rw [ite_eq_left c]
      by_cases d : a > start
      · have d' : start.val < a.val := d
        rw [ite_eq_left d]
        refine ⟨Ordered.append (xs := [(start,a)]) ⟨Nat.le_refl _,d',trivial⟩ (max start.val b.val) (by omega) ?_ order,?_⟩
        · intro r m; rw [List.mem_singleton.mp m]; simp at ab ⊢; omega
        · intro r m
          rcases List.mem_append.mp m with m | m
          · rw [List.mem_singleton.mp m]; simp; omega
          · exact ends r m
      · rw [ite_eq_right d]
        exact ⟨Ordered.append (xs := []) trivial _ (by omega) (by simp) order,ends⟩
    · rw [ite_eq_right c]; exact whole start

/-- The rows which end after `start`. -/
abbrev past (start : Std.U64) (rows : List Range) : List Range := rows.dropWhile fun r => decide (r.2 <= start)

theorem past_has (start : Std.U64) (rows : List Range) (x : Nat) (h : start.val ≤ x) :
    (∀ r ∈ past start rows, ¬ Has x r) ↔ ∀ r ∈ rows, ¬ Has x r := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    rw [past,List.dropWhile_cons]
    split
    · rename_i c
      have c : r.2.val ≤ start.val := of_decide_eq_true c
      rw [List.forall_mem_cons,ih]
      exact ⟨fun h => ⟨fun k => by have := k.2; omega,h⟩,fun h => h.2⟩
    · rfl

theorem past_sub (start : Std.U64) (rows : List Range) : (past start rows).Sublist rows := List.dropWhile_sublist _

/-- The callback's view of the owned ranges' gap. -/
theorem gap_loop {T : Type} (sink : Sink T) (stop : Std.U64) (rows : List Range) (s : core.slice.iter.Iter Range)
    (left : (IteratorSliceIter Range).Yields s rows) (start : Std.U64) (emit : T) :
    (do
      let (start1,emit1) ← nested.NestedRanges.uncovered_loop sink ⟨s,false,stop⟩ start emit
      if start1 < stop then do
        let _ ← sink.call_mut emit1 (start1,stop)
        ok ()
      else ok ()) = (do let _ ← run sink emit (cuts stop start rows); ok ()) := by
  have last (start : Std.U64) (emit : T) : (if start < stop then (do let _ ← sink.call_mut emit (start,stop); ok ()) else ok ()) =
      (do let _ ← run sink emit (if start < stop then [(start,stop)] else []); ok ()) := by
    split_ifs
    · refine Eq.trans ?_ (join _ _ _).symm
      congr 1
      funext ⟨_,e⟩
      simp only [uncurry,run,bind_ok,bind_tc_ok]
    · simp only [run,bind_ok,bind_tc_ok]
  induction rows generalizing s start emit with
  | nil =>
    cases left with
    | nil next =>
      have body : nested.NestedRanges.uncovered_loop.body sink ⟨s,false,stop⟩ start emit = ok (done (start,emit)) := by
        simp only [nested.NestedRanges.uncovered_loop.body,
          core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,Bool.false_eq_true,ite_false,show core.slice.iter.IteratorSliceIter.next s = _ from next,uncurry,bind_ok,bind_tc_ok]
      rw [nested.NestedRanges.uncovered_loop,loop.eq_def]
      simp only [body,bind_ok,bind_tc_ok]
      exact last start emit
  | cons r rows ih =>
    obtain ⟨a,b⟩ := r
    cases left with
    | @cons _ s' _ _ next left =>
      by_cases c : a < stop
      · have body : nested.NestedRanges.uncovered_loop.body sink ⟨s,false,stop⟩ start emit =
            (run sink emit (if a > start then [(start,a)] else []) >>= fun emit => ok (cont (⟨s',false,stop⟩,upto start b,emit))) := by
          simp only [nested.NestedRanges.uncovered_loop.body,
            core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,Bool.false_eq_true,ite_false,show core.slice.iter.IteratorSliceIter.next s = _ from next,uncurry,bind_ok,bind_tc_ok,
            nested.NestedRanges.uncovered.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3Shared1PairU64U64Bool.call_mut,c,decide_true,ite_true]
          split_ifs
          · simp only [run]
            refine Eq.trans ?_ (join _ _ _).symm
            refine (join _ _ _).trans ?_
            congr 1
            funext ⟨_,e⟩
            simp only [uncurry,bind_ok,bind_tc_ok,lift]
          · simp only [run,bind_ok,bind_tc_ok,lift]
        rw [nested.NestedRanges.uncovered_loop,loop.eq_def]
        simp only [body,cuts,ite_eq_left c,run_append]
        refine Eq.trans ?_ (join _ _ _).symm
        refine (congrArg (· >>= _) (join _ _ _)).trans ((join _ _ _).trans ?_)
        congr 1
        funext e
        simp only [bind_ok,bind_tc_ok]
        exact ih s' left (upto start b) e
      · have body : nested.NestedRanges.uncovered_loop.body sink ⟨s,false,stop⟩ start emit = ok (done (start,emit)) := by
          simp only [nested.NestedRanges.uncovered_loop.body,
            core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,Bool.false_eq_true,ite_false,show core.slice.iter.IteratorSliceIter.next s = _ from next,uncurry,bind_ok,bind_tc_ok,
            nested.NestedRanges.uncovered.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3Shared1PairU64U64Bool.call_mut,c,decide_false]
        rw [nested.NestedRanges.uncovered_loop,loop.eq_def]
        simp only [body,bind_ok,bind_tc_ok,cuts,ite_eq_right c]
        exact last start emit

/-- For any callback, `uncovered` is exactly a call for each cut in order. -/
theorem uncovered {T : Type} (sink : Sink T) (self : nested.NestedRanges) (start stop : Std.U64) (emit : T)
    (sorted : self.val.Pairwise fun p q => p.2.val ≤ q.2.val) :
    self.uncovered sink start stop emit = (do let _ ← run sink emit (cuts stop start (past start self.val)); ok ()) := by
  have ds : alloc.vec.Vec.deref self = self.slice := (Slice.eq_iff _ _).mpr (by simp [alloc.vec.Vec.deref,alloc.vec.Vec.val])
  have same : (alloc.vec.Vec.deref self).val = self.val := by simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]
  rw [← same] at sorted ⊢
  obtain ⟨cut,within,split,rest⟩ : ∃ cut ≤ (alloc.vec.Vec.deref self).val.length, (∀ i (h : i < (alloc.vec.Vec.deref self).val.length), ((alloc.vec.Vec.deref self).val[i].2 <= start) ↔ i < cut) ∧
      past start (alloc.vec.Vec.deref self).val = (alloc.vec.Vec.deref self).val.drop cut := by
    generalize (alloc.vec.Vec.deref self).val = rows at sorted
    induction rows with
    | nil => exact ⟨0,Nat.le_refl _,by simp,rfl⟩
    | cons r rows ih =>
      obtain ⟨first,sorted⟩ := List.pairwise_cons.mp sorted
      by_cases c : r.2 <= start
      · obtain ⟨cut,within,split,rest⟩ := ih sorted
        refine ⟨cut + 1,by simp; omega,fun i h => ?_,by rw [past,List.dropWhile_cons]; simp only [c,decide_true,ite_true]; exact rest⟩
        cases i with
        | zero => simp [c]
        | succ i => simp only [List.getElem_cons_succ,split i (by simpa using h)]; omega
      · refine ⟨0,Nat.zero_le _,fun i h => ?_,by rw [past,List.dropWhile_cons]; simp only [c,decide_false,Bool.false_eq_true,ite_false]; rfl⟩
        have c' : ¬ r.2.val ≤ start.val := c
        cases i with
        | zero => simp [c]
        | succ i =>
          have h' : i < rows.length := by simpa using h
          have := first rows[i] (List.getElem_mem h')
          simp only [List.getElem_cons_succ,le_val]; omega
  obtain ⟨first,find,vf⟩ := Straight.result (core.slice.Slice.partition_point.spec
    (nested.NestedRanges.uncovered.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool sink) (alloc.vec.Vec.deref self) start cut within
    (fun i h => by
      change ok (decide (_ <= start),start) = _
      congr 2
      exact decide_eq_decide.mpr (split i h)))
  have opened : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Range) self ⟨first⟩ = ok ((alloc.vec.Vec.deref self).drop first) := by
    change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = _
    have : first.val ≤ (alloc.vec.Vec.deref self).length := by change first.val ≤ (alloc.vec.Vec.deref self).val.length; omega
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
    rw [ds] at this ⊢
    exact ite_eq_left this
  have left := core.iter.traits.iterator.Iterator.Yields.ofSlice ((alloc.vec.Vec.deref self).drop first) 0
  rw [List.drop_zero,show ((alloc.vec.Vec.deref self).drop first).val = (alloc.vec.Vec.deref self).val.drop cut by simp [Slice.drop,vf],← rest] at left
  rw [← gap_loop sink stop _ _ left]
  rw [nested.NestedRanges.uncovered]
  refine (Straight.pass find _).trans ?_
  refine (Straight.pass opened _).trans ?_
  refine (Straight.pass (show core.slice.Slice.iter ((alloc.vec.Vec.deref self).drop first) = ok ⟨(alloc.vec.Vec.deref self).drop first,0⟩ from rfl) _).trans ?_
  exact Straight.pass (show Iterator.take_while.trait_default (IteratorSliceIter Range) _ _ stop = ok ⟨_,false,stop⟩ from rfl) _

/-- `NestedRanges::new` keeps the ranges sorted and apart. Then the calls of `uncovered` are in order, disjoint and never
empty, and cover exactly the bytes of the gap that no range owns. -/
theorem uncovered_bytes (rows : List Range) (start stop : Std.U64) (valid : ∀ r ∈ rows, r.1.val ≤ r.2.val)
    (apart : rows.Pairwise fun p q => p.2.val < q.1.val) :
    rows.Pairwise (fun p q => p.2.val ≤ q.2.val) ∧ Ordered start.val (cuts stop start (past start rows)) ∧
      (∀ r ∈ cuts stop start (past start rows), r.2.val ≤ stop.val) ∧
      ∀ x, (∃ r ∈ cuts stop start (past start rows), Has x r) ↔ start.val ≤ x ∧ x < stop.val ∧ ∀ r ∈ rows, ¬ Has x r := by
  have both : ∀ {p q : Range}, [p,q].Sublist rows → p.2.val < q.1.val := fun h => List.pairwise_iff_forall_sublist.mp apart h
  have each {p q : Range} (h : [p,q].Sublist rows) : p.1.val ≤ q.1.val ∧ p.2.val ≤ q.2.val := by
    have := both h; have := valid p (h.subset (by simp)); have := valid q (h.subset (by simp)); omega
  obtain ⟨order,ends⟩ := cuts_ordered stop start (past start rows) fun r m => valid r ((past_sub start rows).subset m)
  refine ⟨List.pairwise_iff_forall_sublist.mpr fun h => (each h).2,order,ends,fun x => ?_⟩
  rw [cuts_cover stop start _ (List.pairwise_iff_forall_sublist.mpr fun h => (each (h.trans (past_sub start rows))).1) x]
  constructor
  · rintro ⟨p,q,r⟩; exact ⟨p,q,(past_has start rows x p).mp r⟩
  · rintro ⟨p,q,r⟩; exact ⟨p,q,(past_has start rows x p).mpr r⟩

/-- The rows left for a range that starts at `start`. -/
theorem skipped (covered : Slice Range) (start : Std.U64) (rows : List Range) (index : Std.Usize) (left : covered.val.drop index.val = rows) :
    ∃ index', clear.subtract_sorted_loop0_loop0 covered index start = ok index' ∧ covered.val.drop index'.val = past start rows := by
  have cap : covered.val.length ≤ Std.Usize.max := covered.property
  induction rows generalizing index with
  | nil =>
    have full : covered.val.length ≤ index.val := List.drop_eq_nil_iff.mp left
    refine ⟨index,?_,left⟩
    have no : ¬ index < Slice.len covered := by change ¬ index.val < (Slice.len covered).val; simp; omega
    rw [clear.subtract_sorted_loop0_loop0,loop.eq_def]
    simp only [clear.subtract_sorted_loop0_loop0.body,no,ite_false,bind_ok,bind_tc_ok]
  | cons r rows ih =>
    have room : index.val < covered.val.length := by
      have := congrArg List.length left; simp at this; omega
    have yes : index < Slice.len covered := by change index.val < (Slice.len covered).val; simp; omega
    have both := List.drop_eq_getElem_cons room
    rw [left] at both
    obtain ⟨isr,rest⟩ := List.cons.inj both
    have get : Slice.index_usize covered index = ok r := by
      rw [isr]; simp [Slice.index_usize,room]
    obtain ⟨a,b⟩ := r
    by_cases c : b <= start
    · obtain ⟨next,add,wadd,isn⟩ := Straight.plusSize index 1#usize (by simp; omega)
      have isn : next.val = index.val + 1 := isn
      obtain ⟨index',run,is⟩ := ih next (by rw [isn]; exact rest.symm)
      refine ⟨index',?_,by rw [is,past,past,List.dropWhile_cons]; simp only [c,decide_true,ite_true]⟩
      have body : clear.subtract_sorted_loop0_loop0.body covered start index = ok (cont next) := by
        simp only [clear.subtract_sorted_loop0_loop0.body,yes,ite_true,get,uncurry,c,add,wadd,lift,bind_ok,bind_tc_ok]
      rw [← run,clear.subtract_sorted_loop0_loop0,loop.eq_def]
      simp only [body,bind_ok,bind_tc_ok]
      rfl
    · refine ⟨index,?_,by rw [left,past,List.dropWhile_cons]; simp only [c,decide_false,Bool.false_eq_true,ite_false]⟩
      rw [clear.subtract_sorted_loop0_loop0,loop.eq_def]
      simp only [clear.subtract_sorted_loop0_loop0.body,yes,ite_true,get,uncurry,c,ite_false,bind_ok,bind_tc_ok]

theorem floor (a b : Std.U64) (h : a.val < b.val) : core.cmp.impls.OrdU64.min a b = a :=
  UScalar.eq_of_val_eq (by simp; omega)

/-- One range: a call for each cut, and then whatever follows. -/
theorem one_range {T R : Type} (sink : Sink T) (k : T → Result R) (covered : Slice Range) (stop : Std.U64) (rows : List Range)
    (next : Std.Usize) (left : covered.val.drop next.val = rows) (start : Std.U64) (emit : T) :
    (do
      let (emit1,start1) ← clear.subtract_sorted_loop0_loop1 sink covered emit start stop next
      if start1 < stop then do
        let (_,emit2) ← sink.call_mut emit1 (start1,stop)
        k emit2
      else k emit1) = (do let e ← run sink emit (cuts stop start rows); k e) := by
  have cap : covered.val.length ≤ Std.Usize.max := covered.property
  have last (start : Std.U64) (emit : T) :
      (if start < stop then (do let (_,emit2) ← sink.call_mut emit (start,stop); k emit2) else k emit) =
      (do let e ← run sink emit (if start < stop then [(start,stop)] else []); k e) := by
    split_ifs
    · refine Eq.trans ?_ (join _ _ _).symm
      congr 1
      funext ⟨_,e⟩
      simp only [uncurry,run,bind_ok,bind_tc_ok]
    · simp only [run,bind_ok,bind_tc_ok]
  induction rows generalizing next start emit with
  | nil =>
    have full : covered.val.length ≤ next.val := List.drop_eq_nil_iff.mp left
    have no : ¬ next < Slice.len covered := by change ¬ next.val < (Slice.len covered).val; simp; omega
    rw [clear.subtract_sorted_loop0_loop1,loop.eq_def]
    simp only [clear.subtract_sorted_loop0_loop1.body,no,ite_false,uncurry,bind_ok,bind_tc_ok]
    exact last start emit
  | cons r rows ih =>
    have room : next.val < covered.val.length := by
      have := congrArg List.length left; simp at this; omega
    have yes : next < Slice.len covered := by change next.val < (Slice.len covered).val; simp; omega
    have both := List.drop_eq_getElem_cons room
    rw [left] at both
    obtain ⟨isr,rest⟩ := List.cons.inj both
    have get : Slice.index_usize covered next = ok r := by
      rw [isr]; simp [Slice.index_usize,room]
    obtain ⟨a,b⟩ := r
    by_cases c : a < stop
    · obtain ⟨next',add,wadd,isn⟩ := Straight.plusSize next 1#usize (by simp; omega)
      have isn : next'.val = next.val + 1 := isn
      have body : clear.subtract_sorted_loop0_loop1.body sink covered stop emit start next =
          (run sink emit (if a > start then [(start,a)] else []) >>= fun emit =>
            if upto start b >= stop then ok (done (emit,upto start b)) else ok (cont (emit,upto start b,next'))) := by
        simp only [clear.subtract_sorted_loop0_loop1.body,yes,ite_true,get,uncurry,c,floor a stop c,add,wadd,lift,bind_ok,bind_tc_ok]
        by_cases d : a > start
        · simp only [d,ite_true,run]
          refine Eq.trans ?_ (join _ _ _).symm
          refine (join _ _ _).trans ?_
          first
            | rfl
            | (congr 1
               funext ⟨_,e⟩
               simp only [uncurry,bind_ok,bind_tc_ok])
        · simp only [d,ite_false,run,bind_ok,bind_tc_ok]
      rw [clear.subtract_sorted_loop0_loop1,loop.eq_def]
      simp only [body,cuts,ite_eq_left c,run_append]
      refine Eq.trans ?_ (join _ _ _).symm
      refine (congrArg (· >>= _) (join _ _ _)).trans ((join _ _ _).trans ?_)
      congr 1
      funext e
      by_cases d : upto start b >= stop
      · have d' : ¬ upto start b < stop := Nat.not_lt.mpr d
        simp only [d,ite_true,uncurry,bind_ok,bind_tc_ok,d',ite_false,cuts_none stop _ d,run]
      · simp only [d,ite_false,bind_ok,bind_tc_ok]
        exact ih next' (by rw [isn]; exact rest.symm) (upto start b) e
    · rw [clear.subtract_sorted_loop0_loop1,loop.eq_def]
      simp only [clear.subtract_sorted_loop0_loop1.body,yes,ite_true,get,uncurry,c,ite_false,bind_ok,bind_tc_ok,cuts]
      exact last start emit

/-- What is left of all the ranges to clear. -/
def rest : List Range → List Range → List Range
  | _, [] => []
  | rows, (a,b) :: clears => cuts b a (past a rows) ++ rest (past a rows) clears

/-- For any iterator over the ranges to clear and any callback, `subtract_sorted` is exactly a call for each cut in order. -/
theorem subtracted {I S T : Type} (into : core.iter.traits.collect.IntoIterator I Range S) (sink : Sink T) (source : I) (it : S)
    (clears : List Range) (open_ : into.into_iter source = ok it) (left : into.iteratorInst.Yields it clears)
    (covered : Slice Range) (emit : T) :
    clear.subtract_sorted into sink source covered emit = (do let _ ← run sink emit (rest covered.val clears); ok ()) := by
  rw [clear.subtract_sorted]
  refine (Straight.pass open_ _).trans ?_
  suffices all : ∀ (rows : List Range) (index : Std.Usize), covered.val.drop index.val = rows → ∀ emit,
      clear.subtract_sorted_loop0 into sink it covered emit index = (do let _ ← run sink emit (rest rows clears); ok ()) by
    exact all covered.val 0#usize (by simp) emit
  clear open_
  induction clears generalizing it with
  | nil =>
    intro rows index at_ emit
    cases left with
    | nil next =>
      rw [clear.subtract_sorted_loop0,loop.eq_def]
      simp only [clear.subtract_sorted_loop0.body,next,uncurry,bind_ok,bind_tc_ok,rest,run]
  | cons c clears ih =>
    obtain ⟨a,b⟩ := c
    intro rows index at_ emit
    cases left with
    | @cons _ it' _ _ next left =>
      obtain ⟨index',skip,at_'⟩ := skipped covered a rows index at_
      have body : clear.subtract_sorted_loop0.body into sink covered it emit index =
          (run sink emit (cuts b a (past a rows)) >>= fun e => ok (cont (it',e,index'))) := by
        refine Eq.trans ?_ (one_range sink (fun e => ok (cont (it',e,index'))) covered b (past a rows) index' at_' a emit)
        simp only [clear.subtract_sorted_loop0.body,next,uncurry,bind_ok,bind_tc_ok,skip]
        rfl
      rw [clear.subtract_sorted_loop0,loop.eq_def]
      simp only [body,rest,run_append]
      refine Eq.trans ?_ (join _ _ _).symm
      refine (join _ _ _).trans ?_
      congr 1
      funext e
      simp only [bind_ok,bind_tc_ok]
      exact ih it' left (past a rows) index' at_' e

/-- The calls cover exactly the bytes to clear that no writer owns. -/
theorem rest_cover (rows clears : List Range) (sorted : rows.Pairwise fun p q => p.1.val ≤ q.1.val)
    (valid : ∀ r ∈ clears, r.1.val ≤ r.2.val) (apart : clears.Pairwise fun p q => p.2.val ≤ q.1.val) (x : Nat) :
    (∃ r ∈ rest rows clears, Has x r) ↔ (∃ c ∈ clears, Has x c) ∧ ∀ r ∈ rows, ¬ Has x r := by
  induction clears generalizing rows with
  | nil => simp [rest]
  | cons c clears ih =>
    obtain ⟨a,b⟩ := c
    obtain ⟨first,apart⟩ := List.pairwise_cons.mp apart
    have ab := valid (a,b) (by simp)
    have sorted' := sorted.sublist (past_sub a rows)
    have heads : (∃ c ∈ (a,b) :: clears, Has x c) ↔ (a.val ≤ x ∧ x < b.val) ∨ ∃ c ∈ clears, Has x c := by simp [Has]
    rw [heads]
    simp only [rest,List.mem_append,or_and_right,exists_or,cuts_cover b a _ sorted' x,
      ih (past a rows) sorted' (fun r m => valid r (by simp [m])) apart]
    constructor
    · rintro (⟨p,q,r⟩ | ⟨⟨c,m,h⟩,r⟩)
      · exact .inl ⟨⟨p,q⟩,(past_has a rows x p).mp r⟩
      · have k := first c m
        have l := h.1
        simp only at k ab
        exact .inr ⟨⟨c,m,h⟩,(past_has a rows x (by omega)).mp r⟩
    · rintro (⟨⟨p,q⟩,r⟩ | ⟨⟨c,m,h⟩,r⟩)
      · exact .inl ⟨p,q,(past_has a rows x p).mpr r⟩
      · have k := first c m
        have l := h.1
        simp only at k ab
        exact .inr ⟨⟨c,m,h⟩,(past_has a rows x (by omega)).mpr r⟩

/-- The calls are in order, disjoint and never empty. -/
theorem rest_ordered (rows clears : List Range) (owned : ∀ r ∈ rows, r.1.val ≤ r.2.val) (low : Nat)
    (above : ∀ r ∈ clears, low ≤ r.1.val)
    (valid : ∀ r ∈ clears, r.1.val ≤ r.2.val) (apart : clears.Pairwise fun p q => p.2.val ≤ q.1.val) : Ordered low (rest rows clears) := by
  induction clears generalizing rows low with
  | nil => trivial
  | cons c clears ih =>
    obtain ⟨a,b⟩ := c
    obtain ⟨first,apart⟩ := List.pairwise_cons.mp apart
    have ab := valid (a,b) (by simp)
    have la := above (a,b) (by simp)
    have owned' : ∀ r ∈ past a rows, r.1.val ≤ r.2.val := fun r m => owned r ((past_sub a rows).subset m)
    obtain ⟨order,ends⟩ := cuts_ordered b a (past a rows) owned'
    refine Ordered.append (xs := []) trivial a.val la (by simp) ?_
    exact Ordered.append order b.val ab ends
      (ih (past a rows) owned' b.val first (fun r m => valid r (by simp [m])) apart)

#print axioms uncovered_bytes
#print axioms uncovered
#print axioms subtracted
#print axioms rest_cover
#print axioms rest_ordered

end RangeCuts
