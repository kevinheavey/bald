import ResolveExtractPipeline
import Straight

/-! The references that wait for one visit of GNU ld's scan: a sorted part
and a heap of those that arrived since. -/
open Aeneas Aeneas.Std Result
open bald_resolve_extract_pipeline bald_resolve_extract_waiting
open bald_resolve_extract_waiting.scan
open core.iter.traits.iterator
namespace ScanTies

/-- Everything that waits for the visit, in no particular order. -/
def all (t : Ties) : List Std.U64 := t.waited.val ++ (t.arrived : List Std.U64)

def Up (l : List Std.U64) : Prop := l.Pairwise fun a b => a.val ≤ b.val

structure Fine (t : Ties) : Prop where
  waited : Up t.waited.val
  arrived : Up (t.arrived : List Std.U64)

/-- `x` is the least of `l`. -/
def Least (x : Std.U64) (l : List Std.U64) : Prop := x ∈ l ∧ ∀ y ∈ l, x.val ≤ y.val

private theorem shown (w : alloc.vec.into_iter.IntoIter Std.U64) :
    ∃ s : Slice Std.U64, alloc.vec.into_iter.IntoIter.as_slice w = ok s ∧ s.val = w.val :=
  ⟨_,rfl,(show ∀ v : alloc.vec.Vec Std.U64, v.deref.val = v.val from fun _ => by simp [alloc.vec.Vec.deref]) w⟩

theorem empty_exact (t : Ties) : Ties.is_empty t = ok (all t).isEmpty := by
  obtain ⟨w,a⟩ := t
  obtain ⟨s,r,e⟩ := shown w
  unfold Ties.is_empty all
  simp only [r,core.slice.Slice.is_empty,alloc.collections.binary_heap.BinaryHeap.is_empty,bind_ok]
  rw [← e]
  by_cases h : s.val = [] <;> simp [h]

private theorem cmp_val (a b : Std.U64) : (core.cmp.Reverse.Insts.CoreCmpOrd core.cmp.OrdU64).cmp a b = ok (compare b.val a.val) := rfl

private theorem orders (h : List Std.U64) (x : Std.U64) :
    h.mapM ((core.cmp.Reverse.Insts.CoreCmpOrd core.cmp.OrdU64).cmp · x) = ok (h.map fun y => compare x.val y.val) := by
  induction h with
  | nil => rfl
  | cons y h ih => rw [List.mapM_cons,ih,cmp_val]; simp [pure]

private theorem placed (h : List Std.U64) (up : Up h) (x : Std.U64) :
    let n := ((h.map fun y => compare x.val y.val).takeWhile (· == .gt)).length
    Up (h.take n ++ x :: h.drop n) ∧ (h.take n ++ x :: h.drop n).Perm (x :: h) := by
  refine ⟨?_,?_⟩
  · induction h with
    | nil => simp [Up]
    | cons y h ih =>
      obtain ⟨least,rest⟩ := List.pairwise_cons.mp up
      by_cases lt : y.val < x.val
      · have c : compare x.val y.val = .gt := Nat.compare_eq_gt.mpr lt
        simp only [List.map_cons,c,List.takeWhile_cons,beq_self_eq_true,ite_true,List.length_cons,List.take_succ_cons,List.drop_succ_cons,List.cons_append]
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_,ih rest⟩
        rcases List.mem_append.mp hz with m | m
        · exact least z (List.mem_of_mem_take m)
        · rcases List.mem_cons.mp m with e | m
          · subst e; omega
          · exact least z (List.mem_of_mem_drop m)
      · have c : (compare x.val y.val == .gt) = false := by
          rw [beq_eq_false_iff_ne]; exact fun e => lt (Nat.compare_eq_gt.mp e)
        simp only [List.map_cons,c,List.takeWhile_cons,Bool.false_eq_true,ite_false,List.length_nil,List.take_zero,List.drop_zero,List.nil_append]
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_,up⟩
        rcases List.mem_cons.mp hz with e | m
        · subst e; omega
        · have := least z m; omega
  · refine List.perm_middle.trans ?_
    rw [List.take_append_drop]

theorem push_exact (h : List Std.U64) (x : Std.U64) :
    ∃ g : List Std.U64, alloc.collections.binary_heap.BinaryHeap.push (A := alloc.alloc.Global)
      (core.cmp.Reverse.Insts.CoreCmpOrd core.cmp.OrdU64) h x = ok g ∧ Up g ∧ g.Perm (x :: h) := by
  have all (l : List Std.U64) : ∀ h : List Std.U64, Up h → ∃ g : List Std.U64, l.foldlM (fun (h : List Std.U64) x => do
      let orders ← h.mapM ((core.cmp.Reverse.Insts.CoreCmpOrd core.cmp.OrdU64).cmp · x)
      let n := (orders.takeWhile (· == .gt)).length
      ok (h.take n ++ x :: h.drop n)) h = ok g ∧ Up g ∧ g.Perm (l ++ h) := by
    induction l with
    | nil => exact fun h up => ⟨h,rfl,up,.refl _⟩
    | cons x l ih =>
      intro h up
      obtain ⟨a,b⟩ := placed h up x
      obtain ⟨g,run,sorted,perm⟩ := ih _ a
      refine ⟨g,?_,sorted,perm.trans ((List.Perm.append_left l b).trans List.perm_middle)⟩
      rw [List.foldlM_cons,orders,bind_ok]
      exact (bind_ok _ _).trans run
  obtain ⟨g,run,sorted,perm⟩ := all (core.slice.Slice.ties (x :: h)).val [] .nil
  refine ⟨g,run,sorted,?_⟩
  rw [List.append_nil] at perm
  exact perm.trans (core.slice.Slice.ties (x :: h)).property

private theorem peek_val (t : Ties) : Ties.peek t = ok (match t.waited.val, (t.arrived : List Std.U64) with
    | [], a => a.head?
    | z :: _, [] => some z
    | z :: _, y :: _ => some (core.cmp.impls.OrdU64.min y z)) := by
  obtain ⟨w,a⟩ := t
  obtain ⟨s,r,e⟩ := shown w
  unfold Ties.peek
  simp only [r,core.slice.Slice.first,alloc.collections.binary_heap.BinaryHeap.peek,bind_ok,e]
  cases w.val <;> cases (a : List Std.U64) <;> simp [core.option.Option.map,core.option.Option.map_or,
    Ties.peek.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ReverseU64U64.call_once,
    Ties.peek.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once]

theorem peek_exact (t : Ties) (fine : Fine t) :
    ∃ o, Ties.peek t = ok o ∧ (o = none → all t = []) ∧ (∀ x, o = some x → Least x (all t)) := by
  refine ⟨_,peek_val t,?_⟩
  obtain ⟨w,a⟩ := t
  obtain ⟨fw,fa⟩ := fine
  unfold all Least
  dsimp only at fw fa ⊢
  generalize w.val = w at fw ⊢
  change List Std.U64 at a
  cases w with
  | nil =>
    cases a with
    | nil => simp
    | cons y a =>
      refine ⟨by simp,?_⟩
      rintro x ⟨⟩
      have := (List.pairwise_cons.mp fa).1
      simp; exact this
  | cons z w =>
    have fz := (List.pairwise_cons.mp fw).1
    cases a with
    | nil =>
      refine ⟨by simp,?_⟩
      rintro x ⟨⟩
      simp; exact fz
    | cons y a =>
      have fy := (List.pairwise_cons.mp fa).1
      refine ⟨by simp,?_⟩
      rintro x ⟨⟩
      constructor
      · unfold core.cmp.impls.OrdU64.min; split <;> simp
      · intro u hu
        rw [core.cmp.impls.OrdU64.min_val]
        rcases List.mem_append.mp hu with m | m <;> rcases List.mem_cons.mp m with e | m <;>
          first | (subst e; omega) | (have := fy u m; omega) | (have := fz u m; omega)

theorem pop_none (t : Ties) (fine : Fine t) (empty : all t = []) : Ties.pop t = ok (none,t) := by
  obtain ⟨o,run,_,least⟩ := peek_exact t fine
  cases o with
  | some x => have := (least x rfl).1; simp [empty] at this
  | none => simp [Ties.pop,run,core.option.TryOption.branch,core.option.Try.branch,core.option.FromResidual.from_residual]

private theorem next_val (w : alloc.vec.into_iter.IntoIter Std.U64) (x : Std.U64) (ws : List Std.U64) (h : w.val = x :: ws) :
    ∃ u : alloc.vec.into_iter.IntoIter Std.U64, alloc.vec.into_iter.IteratorIntoIter.next w = ok (some x,u) ∧ u.val = ws := by
  have y := Iterator.Yields.ofVec (T := Std.U64) w
  rw [h] at y
  cases y with
  | cons step rest => exact ⟨_,step,(rest.unique (Iterator.Yields.ofVec (T := Std.U64) _)).symm⟩

private theorem first_eq (o : Option Std.U64) (x : Std.U64) :
    core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU64) o (some x) = ok (decide (o = some x)) := by
  cases o <;> simp [core.option.PartialEqOption.eq,liftFun2]

theorem pop_exact (t : Ties) (fine : Fine t) (some_ : all t ≠ []) :
    ∃ x u, Ties.pop t = ok (some x,u) ∧ Fine u ∧ (all t).Perm (x :: all u) ∧ Least x (all t) ∧ Ties.peek t = ok (some x) := by
  obtain ⟨o,run,none_,least⟩ := peek_exact t fine
  cases o with
  | none => exact absurd (none_ rfl) some_
  | some x =>
    have least := least x rfl
    obtain ⟨w,a⟩ := t
    obtain ⟨fw,fa⟩ := fine
    obtain ⟨s,r,e⟩ := shown w
    have val := (peek_val ⟨w,a⟩).symm.trans run
    unfold Ties.pop
    simp only [run,core.option.TryOption.branch,core.option.Try.branch,bind_ok,r,core.slice.Slice.first,e,first_eq]
    simp only [all] at least ⊢
    dsimp only at fw fa val
    change List Std.U64 at a
    by_cases here : w.val.head? = some x
    · obtain ⟨ws,ew⟩ : ∃ ws, w.val = x :: ws := by
        cases h : w.val with
        | nil => simp [h] at here
        | cons z ws => simp [h] at here; exact ⟨ws,by rw [here]⟩
      obtain ⟨u,step,eu⟩ := next_val w x ws ew
      refine ⟨x,⟨u,a⟩,by simp only [here,decide_true,ite_true,step,bind_ok,uncurry],⟨?_,fa⟩,?_,least,rfl⟩
      · rw [ew] at fw; dsimp only; rw [eu]; exact (List.pairwise_cons.mp fw).2
      · dsimp only; rw [ew,eu]; exact .refl _
    · obtain ⟨rest,ea⟩ : ∃ rest, a = x :: rest := by
        cases h : w.val with
        | nil =>
          cases a with
          | nil => simp [h] at val
          | cons y rest => simp [h] at val; exact ⟨rest,by rw [val]⟩
        | cons z ws =>
          cases a with
          | nil => simp [h] at val here; exact absurd (congrArg UScalar.val val) here
          | cons y rest =>
            simp [h] at val here
            refine ⟨rest,?_⟩
            unfold core.cmp.impls.OrdU64.min at val
            split at val
            · exact absurd (congrArg UScalar.val val) here
            · rw [val]
      subst ea
      exact ⟨x,⟨w,rest⟩,by simp only [here,decide_false,Bool.false_eq_true,ite_false,alloc.collections.binary_heap.BinaryHeap.pop,bind_ok,
        uncurry,List.tail_cons],⟨fw,(List.pairwise_cons.mp fa).2⟩,List.perm_middle,least,rfl⟩

theorem unsorted_exact (t : Ties) (room : (all t).length ≤ Usize.max) :
    ∃ v, Ties.into_unsorted t = ok v ∧ v.val.Perm (all t) := by
  obtain ⟨w,a⟩ := t
  change List Std.U64 at a
  have perm := (core.slice.Slice.ties a).property
  have heap (l : List Std.U64) : (alloc.collections.binary_heap.IntoIter.Insts.CoreIterTraitsIteratorIterator
      (core.cmp.Reverse Std.U64) alloc.alloc.Global).Yields l l := by
    induction l with
    | nil => exact .nil (t := []) rfl
    | cons x l ih => exact .cons (t := l) rfl ih
  have mapped := (heap (core.slice.Slice.ties a).val).map
    Ties.into_unsorted.closure.Insts.CoreOpsFunctionFnMutTupleReverseU64U64 () id (fun _ _ => rfl)
  have both := (Iterator.Yields.ofVec w).chain mapped
  rw [List.map_id] at both
  have same : (w.val ++ (core.slice.Slice.ties a).val).Perm (w.val ++ a) := List.Perm.append_left _ perm
  obtain ⟨v,run,ev⟩ := both.collect (by rw [same.length_eq]; exact room)
  refine ⟨v,?_,ev ▸ same⟩
  unfold Ties.into_unsorted
  simp only [alloc.collections.binary_heap.BinaryHeap.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    Iterator.map.default,Iterator.chain.default,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok]
  exact run

theorem new_exact (v : alloc.vec.Vec Std.U64) : ∃ t, Ties.new v = ok t ∧ Fine t ∧ (all t).Perm v.val := by
  obtain ⟨s,run,perm,sorted⟩ := Straight.result (core.slice.Slice.sort_unstable_u64.spec v.slice)
  refine ⟨⟨(⟨s⟩ : alloc.vec.Vec Std.U64),([] : List Std.U64)⟩,?_,⟨sorted,.nil⟩,?_⟩
  · unfold Ties.new
    simp only [alloc.vec.Vec.deref_mut,lift,bind_ok,alloc.vec.IntoIteratorVec.into_iter,
      alloc.collections.binary_heap.BinaryHeapTGlobal.new]
    refine (congrArg (· >>= _) run).trans ?_
    exact (bind_ok _ _).trans (bind_ok _ _)
  · unfold all
    rw [List.append_nil]
    exact perm

theorem default_exact : ∃ t, Ties.Insts.CoreDefaultDefault.default = ok t ∧ Fine t ∧ all t = [] := by
  have none_ : (alloc.vec.Vec.new Std.U64).val = [] := by simp
  refine ⟨⟨alloc.vec.Vec.new Std.U64,([] : List Std.U64)⟩,?_,⟨?_,.nil⟩,?_⟩
  · unfold Ties.Insts.CoreDefaultDefault.default
    simp only [alloc.vec.into_iter.IntoIter.Insts.CoreDefaultDefault.default,
      alloc.collections.binary_heap.BinaryHeapTGlobal.Insts.CoreDefaultDefault.default,bind_ok]
    exact bind_ok _ _
  · exact none_ ▸ .nil
  · unfold all; rw [List.append_nil]; exact none_

#print axioms peek_exact
end ScanTies
