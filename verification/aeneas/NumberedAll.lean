import MapRun
import PartialLoop

/-! A test of all elements of a slice with their numbers, as in `entries.iter().enumerate().all(..)`. -/
open Aeneas Aeneas.Std Result ControlFlow
open PartialLoop (bound returns)
open ParseRun (same)
open core.iter.traits.iterator (IteratorEnumerate IteratorSliceIter)
namespace NumberedAll

/-- `all` over the numbered elements of a slice, with a test that keeps its state. -/
theorem every {T P : Type} {pred : core.ops.function.FnMut P (Std.Usize × T) Bool} {p : P} {s : Slice T} {r} (own : ∀ x b q, pred.call_mut p x = ok (b,q) → q = p)
    (run : core.iter.traits.iterator.Iterator.all.default (IteratorEnumerate (IteratorSliceIter T)) pred ⟨⟨s,0⟩,0#usize⟩ p = ok (true,r)) :
    ∀ (j : Nat) x, s.val[j]? = some x → ∃ n : Std.Usize, n.val = j ∧ pred.call_mut p (n,x) = ok (true,p) := by
  unfold core.iter.traits.iterator.Iterator.all.default core.iter.traits.iterator.Iterator.find.default at run
  obtain ⟨⟨bad,rest⟩,loops,run⟩ := bound run
  obtain ⟨none_,_⟩ := Prod.mk.inj (same run)
  replace none_ : bad = none := by cases bad <;> simp_all
  subst none_
  refine returns (inv := fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T) × P => x.2 = p ∧ x.1.iter.slice = s ∧ x.1.count.val = x.1.iter.i ∧
      ∀ j < x.1.iter.i, ∀ y, s.val[j]? = some y → ∃ n : Std.Usize, n.val = j ∧ pred.call_mut p (n,y) = ok (true,p))
    (post := fun x => x.1 = none → ∀ (j : Nat) y, s.val[j]? = some y → ∃ n : Std.Usize, n.val = j ∧ pred.call_mut p (n,y) = ok (true,p)) ?_
    ⟨rfl,rfl,rfl,by simp⟩ loops rfl
  rintro ⟨it,q⟩ r ⟨rfl,rfl,count,so⟩ body
  dsimp only at count so body
  obtain ⟨⟨o,next⟩,took,body⟩ := bound body
  rcases MapRun.enumerated took with ⟨rfl,past⟩ | ⟨x,rfl,at_,iter,count'⟩
  · cases same body
    intro _ j y is
    exact so j (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp is).1 past) y is
  · obtain ⟨⟨yes,q'⟩,ask,body⟩ := bound body
    simp only [core.ops.function.FnMut.negate] at ask
    obtain ⟨⟨b,q''⟩,ran,is⟩ := bound ask
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same is)
    obtain rfl := own _ _ _ ran
    cases b with
    | false => cases same body; intro no; cases no
    | true =>
      cases same body
      refine ⟨rfl,by rw [iter],by rw [iter,count',count],fun j lt y is => ?_⟩
      rw [iter] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact so j lt y is
      · cases at_.symm.trans is
        exact ⟨_,count,ran⟩

#print axioms every
end NumberedAll
