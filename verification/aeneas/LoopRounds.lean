import Aeneas

/-! One round of a translated loop. -/
open Aeneas Aeneas.Std Result
namespace LoopRounds
variable {α β γ : Type}

/-- A round that goes on. -/
theorem more {body : α → Result (ControlFlow α β)} {x y : α} (h : body x = ok (.cont y)) : loop body x = loop body y := by
  rw [loop.eq_1]; simp [h]

/-- The last round. -/
theorem last {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop.eq_1]; simp [h]

/-- A continuation that only returns what it gets. -/
theorem returns (m : Result α) (f : α → Result α) (h : ∀ x, f x = ok x) : (m >>= f) = m := by
  rw [show f = .ok from funext h]; exact Std.bind_pure m

/-- A slice iterator before one of its items, and at its end. -/
theorem item (s : Slice α) (i : Nat) (x : α) (xs : List α) (h : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some x,⟨s,i+1⟩) ∧ s.val.drop (i+1) = xs ∧ x ∈ s.val := by
  have inside : i < s.val.length := by
    by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  have mem : x ∈ s.val := List.mem_of_mem_drop (h ▸ List.mem_cons_self)
  rw [List.drop_eq_getElem_cons inside,List.cons.injEq] at h
  exact ⟨by simp [core.slice.iter.IteratorSliceIter.next,inside]; exact h.1,h.2,mem⟩

theorem noItem (s : Slice α) (i : Nat) (h : s.val.drop i = []) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (none,⟨s,i⟩) := by
  have past : ¬ i < s.val.length := by simpa using List.drop_eq_nil_iff.mp h
  simp [core.slice.iter.IteratorSliceIter.next,past]

/-- A range before one of its numbers, and at its end. -/
theorem number (a b : Std.Usize) (h : a.val < b.val) :
    ∃ n : Std.Usize, n.val = a.val + 1 ∧ core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a,b⟩ = ok (some a,⟨n,b⟩) := by
  have small : a.val < UScalar.max .Usize := by
    have := UScalar.hmax b
    rw [UScalar.max]; omega
  let n := UScalar.ofNatCore (ty := .Usize) (a.val + 1) (Nat.lt_of_le_of_lt h b.bv.isLt)
  have val : n.val = a.val + 1 := rfl
  refine ⟨n,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

theorem noNumber (a b : Std.Usize) (h : ¬ a.val < b.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a,b⟩ = ok (none,⟨a,b⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

end LoopRounds
