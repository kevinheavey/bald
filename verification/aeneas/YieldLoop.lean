import IteratorIndex
import PartialLoop

/-! A loop over a known list of elements: what its result satisfies, if it returns. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator (Iterator)
open PartialLoop (Gives)
namespace YieldLoop

/-- A loop over what an iterator yields. `inv` is about the elements before, and `mk` puts the state together. -/
theorem along {I T A α β : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs)
    {body : α → Result (ControlFlow α β)} (mk : I → A → α) (inv : List T → A → Prop) {post : β → Prop}
    (more : ∀ i j x a before, it.next i = ok (some x,j) → x ∈ xs → inv before a → Gives (body (mk i a)) fun r =>
      match r with | cont y => ∃ b, y = mk j b ∧ inv (before ++ [x]) b | done y => post y)
    (stop : ∀ i j a, it.next i = ok (none,j) → inv xs a → Gives (body (mk i a)) fun r =>
      match r with | cont _ => False | done y => post y) {a : A} (start : inv [] a) : Gives (loop body (mk i a)) post := by
  suffices ∀ before a, inv before a → (∀ i j a, it.next i = ok (none,j) → inv (before ++ xs) a → Gives (body (mk i a)) fun r =>
      match r with | cont _ => False | done y => post y) → Gives (loop body (mk i a)) post from
    this [] a start (by simpa using stop)
  clear stop start a
  induction h with
  | nil last =>
    intro before a here stop
    rw [loop.eq_def]
    refine Gives.step fun r ran => ?_
    have := stop _ _ _ last (by simpa using here) r ran
    cases r with
    | cont y => exact this.elim
    | done y => exact Gives.ret this
  | @cons s t x xs step _ ih =>
    intro before a here stop
    rw [loop.eq_def]
    refine Gives.step fun r ran => ?_
    have next := more _ _ _ _ _ step (by simp) here r ran
    cases r with
    | cont y =>
      obtain ⟨b,rfl,there⟩ := next
      exact ih (fun i j x a before n m => more i j x a before n (by simp [m])) (before ++ [x]) b there (by simpa using stop)
    | done y => exact Gives.ret next

/-- The elements of a slice with their positions. -/
theorem numbered {α : Type} (s : Slice α) : ∃ xs : List (Std.Usize × α),
    (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter α)).Yields ⟨⟨s,0⟩,0#usize⟩ xs ∧
      xs.map (·.2) = s.val ∧ ∀ p ∈ xs, s.val[p.1.val]? = some p.2 := by
  suffices ∀ (ys : List α) (i : Std.Usize), s.val.drop i.val = ys → ∃ xs : List (Std.Usize × α),
      (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter α)).Yields ⟨⟨s,i.val⟩,i⟩ xs ∧
        xs.map (·.2) = ys ∧ ∀ p ∈ xs, s.val[p.1.val]? = some p.2 from this s.val 0#usize (by simp)
  intro ys
  induction ys with
  | nil => exact fun i rest => ⟨[],.nil (Relr.Dynamic.Extracted.stop s i rest),rfl,by simp⟩
  | cons y ys ih =>
    intro i rest
    obtain ⟨j,_,_,step,tail,_⟩ := Relr.Dynamic.Extracted.stepEnum s i y ys rest
    obtain ⟨xs,yields,are,places⟩ := ih j tail
    refine ⟨(i,y) :: xs,.cons step yields,by simp [are],?_⟩
    simp only [List.forall_mem_cons]
    exact ⟨by rw [← List.head?_drop,rest]; rfl,places⟩

end YieldLoop
