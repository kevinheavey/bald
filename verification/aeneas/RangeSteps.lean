import Aeneas

/-! The numbers that `(lo..hi).step_by(step)` gives. -/
open Aeneas Aeneas.Std Result core.iter.adapters core.iter.traits.iterator
namespace RangeSteps

set_option linter.unusedSimpArgs false

abbrev ranges := IteratorRange core.iter.range.StepUsize

/-- The numbers from `a` on, below `len`. -/
inductive Offsets (step len : Nat) : Nat → List Std.Usize → Prop
  | nil {a : Nat} (done : len ≤ a) : Offsets step len a []
  | cons (x : Std.Usize) (rest : List Std.Usize) (more : x.val < len)
      (tail : Offsets step len (min (x.val + step) len) rest) : Offsets step len x.val (x :: rest)

theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧ core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

theorem skip (n : Nat) (lo hi : Std.Usize) (h : lo.val ≤ hi.val) :
    ∃ j : Std.Usize, j.val = min (lo.val + n) hi.val ∧ step_by.skipN ranges ⟨lo,hi⟩ n = ok ⟨j,hi⟩ := by
  induction n generalizing lo with
  | zero => exact ⟨lo,by omega,rfl⟩
  | succ n ih =>
    by_cases more : lo.val < hi.val
    · obtain ⟨j,val,next⟩ := advance lo hi more
      obtain ⟨k,kv,run⟩ := ih j (by omega)
      refine ⟨k,by omega,?_⟩
      rw [step_by.skipN]
      simp only [next,bind_ok]
      exact run
    · refine ⟨lo,by omega,?_⟩
      rw [step_by.skipN]
      simp only [stop lo hi more,bind_ok]
      rfl

theorem stepped (step lo hi : Std.Usize) (pos : 0 < step.val) (h : lo.val ≤ hi.val) :
    ∃ xs, (IteratorStepBy ranges).Yields ⟨⟨lo,hi⟩,step⟩ xs ∧ Offsets step.val hi.val lo.val xs := by
  generalize e : hi.val - lo.val = n
  induction n using Nat.strongRecOn generalizing lo with
  | _ n ih =>
    by_cases more : lo.val < hi.val
    · obtain ⟨j,val,next⟩ := advance lo hi more
      obtain ⟨k,kv,run⟩ := skip (step.val - 1) j hi (by omega)
      have kv' : k.val = min (lo.val + step.val) hi.val := by omega
      obtain ⟨xs,ys,o⟩ := ih (hi.val - k.val) (by omega) k (by omega) rfl
      refine ⟨lo :: xs,.cons (t := ⟨⟨k,hi⟩,step⟩) ?_ ys,.cons lo xs more (kv' ▸ o)⟩
      change step_by.IteratorStepBy.next ranges _ = _
      simp only [step_by.IteratorStepBy.next,next,bind_ok]
      change (do let iter ← step_by.skipN ranges ⟨j,hi⟩ (step.val - 1); ok _) = _
      simp only [run,bind_tc_ok]
    · refine ⟨[],.nil (t := ⟨⟨lo,hi⟩,step⟩) ?_,.nil (by omega)⟩
      change step_by.IteratorStepBy.next ranges _ = _
      simp only [step_by.IteratorStepBy.next,stop lo hi more,bind_ok]
      rfl

theorem below {step len a : Nat} {xs : List Std.Usize} (h : Offsets step len a xs) :
    ∀ x ∈ xs, x.val < len := by
  induction h with
  | nil => simp
  | cons x rest more _ ih => intro y m; rcases List.mem_cons.mp m with rfl | m; exacts [more,ih y m]

end RangeSteps
