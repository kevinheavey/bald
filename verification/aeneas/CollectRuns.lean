import WasmRun
import ParLaws
import CollectOnce

/-! What a `map` and `collect` that returned has called, on one thread or on several. -/
open Aeneas Aeneas.Std Result
namespace CollectRuns
open WasmRun

/-- `each` has a result only if every call has one. -/
theorem each_all {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → List.Forall₂ (fun x y => f x = ok y) xs ys
  | [], ys, h => by cases same h; exact .nil
  | x :: xs, ys, h => by
    unfold bald_par.each at h
    unbind h with y, h1
    unbind h with zs, h2
    cases same h
    exact .cons h1 (each_all h2)

/-- One step of a range. -/
theorem range_step {a hi : Std.Usize} {o it} (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a, hi⟩ = ok (o, it)) :
    (a.val < hi.val ∧ o = some a ∧ ∃ n : Std.Usize, it = ⟨n, hi⟩ ∧ n.val = a.val+1) ∨ hi.val ≤ a.val ∧ o = none := by
  by_cases lt : a.val < hi.val
  · have small : a.val < UScalar.max .Usize := by
      have := UScalar.hmax hi
      rw [UScalar.max]
      omega
    simp [core.iter.range.IteratorRange.next, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt,
      core.iter.range.UScalarStep.forward_checked, lt, small] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨lt, rfl, _, rfl, rfl⟩
  · simp [core.iter.range.IteratorRange.next, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, lt] at h
    exact .inr ⟨by omega, h.1.symm⟩

end CollectRuns
