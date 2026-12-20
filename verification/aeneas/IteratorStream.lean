import Aeneas
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator

/-! Successful forward consumption through the first None. An iterator
that resumes after None still satisfies this relation for one traversal. -/
namespace IteratorStream

variable {I T P : Type}

inductive Reads (next : I → Result (Option T × I)) : I → List T → Prop
  | nil {i j} (stop : next i = ok (none,j)) : Reads next i []
  | cons {i j x xs} (step : next i = ok (some x,j)) (rest : Reads next j xs) :
      Reads next i (x::xs)

theorem Reads.rewind {next : I → Result (Option T × I)} {i j xs}
    (read : Reads next j xs) (eq : next i = next j) : Reads next i xs := by
  cases read with
  | nil stop => exact .nil (eq.trans stop)
  | cons step rest => exact .cons (eq.trans step) rest

theorem sliceFrom (s : Slice T) (k : Nat) :
    Reads core.slice.iter.IteratorSliceIter.next ⟨s,k⟩ (s.val.drop k) := by
  by_cases h : k < s.val.length
  · rw [List.drop_eq_getElem_cons h]
    refine Reads.cons (j := ⟨s,k+1⟩) ?_ (sliceFrom s (k+1))
    simp [core.slice.iter.IteratorSliceIter.next, h]
    rfl
  · rw [List.drop_eq_nil_of_le (by omega)]
    exact Reads.nil (j := ⟨s,k⟩) (by simp [core.slice.iter.IteratorSliceIter.next, h])
termination_by s.val.length - k

theorem slice (s : Slice T) :
    Reads (IteratorSliceIter T).next ⟨s,0⟩ s.val := by
  simpa using sliceFrom s 0

theorem filter (it : Iterator I T) (pred : core.ops.function.FnMut P T Bool)
    (p : P) (keep : T → Bool)
    (test : ∀ a, pred.call_mut p a = ok (keep a,p)) {i xs}
    (read : Reads it.next i xs) :
    Reads (IteratorFilter it pred).next ⟨i,p⟩ (xs.filter keep) := by
  induction read with
  | @nil i j h =>
    apply Reads.nil (j := ⟨j,p⟩)
    change core.iter.adapters.filter.Filter.next _ _ _ = _
    unfold core.iter.adapters.filter.Filter.next
    rw [loop.eq_def]
    simp [h]
  | @cons i j x xs h _ ih =>
    by_cases accept : keep x
    · rw [List.filter_cons_of_pos accept]
      refine Reads.cons ?_ ih
      change core.iter.adapters.filter.Filter.next _ _ _ = _
      unfold core.iter.adapters.filter.Filter.next
      rw [loop.eq_def]
      simp [h, test, accept]
    · rw [List.filter_cons_of_neg accept]
      have eq : (IteratorFilter it pred).next ⟨i,p⟩ = (IteratorFilter it pred).next ⟨j,p⟩ := by
        change core.iter.adapters.filter.Filter.next it pred _ = core.iter.adapters.filter.Filter.next it pred _
        unfold core.iter.adapters.filter.Filter.next
        rw [loop.eq_def]
        simp [h, test, accept]
      exact ih.rewind eq

/-- The predicate's behavior need only be known on elements of the traversal. -/
theorem findOn {I T P : Type} (it : Iterator I T) (test : core.ops.function.FnMut P T Bool)
    (p : P) (keep : T → Bool) {i : I} {xs : List T}
    (read : IteratorStream.Reads it.next i xs)
    (valid : ∀ x ∈ xs, test.call_mut p x = ok (keep x, p)) :
    ∃ j, Iterator.find.default it test i p = ok (xs.find? keep, j) := by
  induction read with
  | @nil i j stop =>
    refine ⟨j, ?_⟩
    unfold Iterator.find.default
    rw [loop.eq_def]
    simp [stop]
  | @cons i j x xs step _ ih =>
    have first := valid x (by simp)
    by_cases yes : keep x
    · refine ⟨j, ?_⟩
      unfold Iterator.find.default
      rw [loop.eq_def]
      simp [step, first, yes]
    · obtain ⟨k, hk⟩ := ih fun s mem => valid s (List.mem_cons_of_mem _ mem)
      refine ⟨k, ?_⟩
      unfold Iterator.find.default
      rw [loop.eq_def]
      simp [step, first, yes]
      exact hk

theorem find (it : Iterator I T) (pred : core.ops.function.FnMut P T Bool)
    (p : P) (keep : T → Bool)
    (test : ∀ a, pred.call_mut p a = ok (keep a,p)) {i xs}
    (read : Reads it.next i xs) :
    ∃ j, Iterator.find.default it pred i p = ok (xs.find? keep,j) := by
  exact findOn it pred p keep read (fun x _ => test x)

theorem any (it : Iterator I T) (pred : core.ops.function.FnMut P T Bool)
    (p : P) (keep : T → Bool)
    (test : ∀ a, pred.call_mut p a = ok (keep a,p)) {i xs}
    (read : Reads it.next i xs) :
    ∃ j, Iterator.any.default it pred i p = ok (xs.any keep,j) := by
  obtain ⟨j,h⟩ := find it pred p keep test read
  refine ⟨j, ?_⟩
  simp [Iterator.any.default, h, List.isSome_find?]

open core.iter.adapters.chain

theorem chainRight {J : Type} (left : Iterator J T) (right : Iterator I T)
    {j ys} (read : Reads right.next j ys) :
    Reads (Chain.next left right) ⟨none,j⟩ ys := by
  induction read with
  | @nil i j h => exact .nil (j := ⟨none,j⟩) (by simp [Chain.next, h])
  | @cons i j x xs h _ ih => exact .cons (by simp [Chain.next, h]) ih

theorem chain {J : Type} (left : Iterator J T) (right : Iterator I T)
    {i j xs ys} (l : Reads left.next i xs) (r : Reads right.next j ys) :
    Reads (Chain.next left right) ⟨some i,j⟩ (xs ++ ys) := by
  induction l with
  | @nil i k h =>
    rw [List.nil_append]
    exact (chainRight left right r).rewind (by simp [Chain.next, h])
  | @cons i k x xs h _ ih =>
    rw [List.cons_append]
    exact .cons (by simp [Chain.next, h]) ih

theorem once (a : T) : Reads (IteratorOnce T).next ⟨some a⟩ [a] :=
  .cons (j := ⟨none⟩) rfl (.nil (j := ⟨none⟩) rfl)

end IteratorStream
