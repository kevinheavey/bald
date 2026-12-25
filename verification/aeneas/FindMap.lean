import IteratorStream

/-! `Iterator::find_map` over an iterator whose items are known. -/
open Aeneas Aeneas.Std Result
namespace FindMap
set_option maxHeartbeats 1000000

/-- What a search with `find_map` returns, if its closure keeps its state. -/
theorem on {I T B P : Type} (it : core.iter.traits.iterator.Iterator I T) (ask : core.ops.function.FnMut P T (Option B)) (p : P)
    (answer : T → Option B) {i : I} {xs : List T} (read : IteratorStream.Reads it.next i xs) (valid : ∀ x ∈ xs, ask.call_mut p x = ok (answer x,p)) :
    ∃ j, core.iter.traits.iterator.Iterator.find_map.default it ask i p = ok (xs.findSome? answer,j) := by
  induction read with
  | @nil i j stop =>
    refine ⟨j,?_⟩
    unfold core.iter.traits.iterator.Iterator.find_map.default
    rw [loop.eq_def]
    simp [stop]
  | @cons i j x xs step _ ih =>
    have first := valid x (by simp)
    cases got : answer x with
    | some b =>
      refine ⟨j,?_⟩
      unfold core.iter.traits.iterator.Iterator.find_map.default
      rw [loop.eq_def]
      simp [step,first,got]
    | none =>
      obtain ⟨k,ran⟩ := ih fun y mem => valid y (List.mem_cons_of_mem _ mem)
      refine ⟨k,?_⟩
      unfold core.iter.traits.iterator.Iterator.find_map.default
      rw [loop.eq_def]
      simp [step,first,got]
      exact ran

#print axioms on
end FindMap
