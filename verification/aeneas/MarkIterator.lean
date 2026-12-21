import MarkArithmetic

/-! The same enumeration mechanism traverses row descriptors and the
word slice within each row. The machine counter equals the slice cursor
even after the last item. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator core.iter.adapters.enumerate
namespace Wasm.Marks

variable {T : Type}

def cursor (s : Slice T) (i : Std.Usize) : Enumerate (core.slice.iter.Iter T) :=
  ⟨⟨s,i.val⟩,i⟩

theorem finish (s : Slice T) (i : Std.Usize) (empty : s.val.drop i.val = []) :
    IteratorEnumerate.next (IteratorSliceIter T) (cursor s i) = ok (none,cursor s i) := by
  have done := List.drop_eq_nil_iff.mp empty
  simp [cursor,IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,Nat.not_lt_of_ge done]

theorem move (s : Slice T) (i : Std.Usize) {x : T} {xs : List T}
    (tail : s.val.drop i.val = x :: xs) :
    ∃ j : Std.Usize, IteratorEnumerate.next (IteratorSliceIter T) (cursor s i) =
      ok (some (i,x),cursor s j) ∧ j.val = i.val+1 ∧ s.val.drop j.val = xs := by
  have present : s.val[i.val]? = some x := by rw [← List.head?_drop,tail]; rfl
  obtain ⟨valid,rfl⟩ := List.getElem?_eq_some_iff.mp present
  have bound := s.property
  obtain ⟨j,add,eq⟩ := returned (Std.Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
  simp at eq
  refine ⟨j,?_,eq,?_⟩
  · simp [cursor,IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,valid,add,eq]
  · rw [eq,← List.drop_drop,tail]; rfl

#print axioms finish
#print axioms move
end Wasm.Marks
