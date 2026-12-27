import FileParts

/-! The name predicates index by section ID. They need only be defined
on IDs actually present in the order, including when there are gaps. -/
namespace DriverStaticRows
open Aeneas Aeneas.Std Result FileParts

theorem position {T P : Type} (pred : core.ops.function.FnMut P T Bool)
    (xs : Slice T) (p : P)
    (defined : ∀ x ∈ xs.val, ∃ b, pred.call_mut p x = ok (b,p)) :
    ∃ r, core.slice.iter.IteratorSliceIter.position pred ⟨xs,0⟩ p = ok r ∧
      ∀ i, r.1 = some i → i.val < xs.val.length := by
  unfold core.slice.iter.IteratorSliceIter.position core.iter.traits.iterator.Iterator.position.default
  refine sweep xs _ (fun it n => (it,p,n)) (fun k n => n.val = k) _ ?_ ?_ 0#usize rfl
  · intro k x n here eq
    have lt := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨b,test⟩ := defined x (List.mem_of_getElem? here)
    unfold core.iter.traits.iterator.Iterator.positionStep
    simp [next_some here,test]
    cases b
    · obtain ⟨m,add,_,val⟩ := Straight.plusSize n 1#usize (by have := xs.property; scalar_tac)
      exact .inl ⟨m,by simp [add],by simp [val,eq]⟩
    · right; exact ⟨some n,⟨⟨xs,k+1⟩,rfl⟩,by simp [eq,lt]⟩
  · intro n _
    unfold core.iter.traits.iterator.Iterator.positionStep
    simp [next_none]

#print axioms position
end DriverStaticRows
