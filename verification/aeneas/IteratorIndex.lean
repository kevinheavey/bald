import Aeneas

/-! Enumerating a slice before filtering preserves its original indices.
A successful increment follows from the slice length bound. -/
open Aeneas Aeneas.Std Result
namespace Relr.Dynamic.Extracted

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

abbrev enumerate {α : Type} (s : Slice α) (i : Std.Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α) := ⟨⟨s, i.val⟩, i⟩

abbrev advance {α : Type} :=
  core.iter.adapters.enumerate.IteratorEnumerate.next
    (core.iter.traits.iterator.IteratorSliceIter α)

theorem stop {α : Type} (s : Slice α) (i : Std.Usize) (h : s.val.drop i.val = []) :
    advance (enumerate s i) = ok (none, enumerate s i) := by
  simp [advance, enumerate, core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next,
    Nat.not_lt.mpr (List.drop_eq_nil_iff.mp h)]

theorem stepEnum {α : Type} (s : Slice α) (i : Std.Usize) (x : α) (xs : List α)
    (h : s.val.drop i.val = x :: xs) :
    ∃ j : Std.Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 ∧
      advance (enumerate s i) = ok (some (i, x), enumerate s j) ∧
      s.val.drop j.val = xs ∧ (j.val = s.val.length ↔ xs = []) := by
  have len := congrArg List.length h
  simp at len
  have hi : i.val < s.val.length := by omega
  rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at h
  obtain ⟨j, inc, hj⟩ := returned (Usize.add_spec (x := i) (y := 1#usize) (by have := s.property; scalar_tac))
  change j.val = i.val + 1 at hj
  refine ⟨j, inc, hj, ?_, by rw [hj]; exact h.2, ?_⟩
  · simp [advance, enumerate, core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next,
      hi, inc, hj]
    exact h.1
  · rw [← List.length_eq_zero_iff]
    omega

end Relr.Dynamic.Extracted
