import Aeneas

/-! Collect a successful computation at every index. Keep the
per-index property and the actual return value in output order. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Batch

theorem staged {α β : Type} (f : α → Result β) (xs : List α) (p : Nat → α → β → Prop)
    (each : ∀ i x, xs[i]? = some x → ∃ v, f x = ok v ∧ p i x v) :
    ∃ ys, xs.mapM f = ok ys ∧ ys.length = xs.length ∧
      ∀ i x, xs[i]? = some x → ∃ v, ys[i]? = some v ∧ f x = ok v ∧ p i x v := by
  induction xs generalizing p with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨v,run,head⟩ := each 0 x rfl
    obtain ⟨ys,mapped,len,all⟩ := ih (fun i => p (i+1)) (fun i y h => each (i+1) y h)
    refine ⟨v::ys,?_,by simp [len],?_⟩
    · rw [List.mapM_cons,run,bind_tc_ok,mapped,bind_tc_ok]
      rfl
    · rintro (_|i) y h
      · simp only [List.getElem?_cons_zero,Option.some.injEq] at h
        subst y
        exact ⟨v,rfl,run,head⟩
      · exact all i y h

end LinkReference.Batch
