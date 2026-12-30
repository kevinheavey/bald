import LoopRounds

/-! What a run that succeeds says about its steps and loops. -/
open Aeneas Aeneas.Std Result
namespace LoopInverse
set_option linter.unusedSimpArgs false

/-- A step of a run that succeeds. -/
theorem step {α β} {x : Result α} {f : α → Result β} {v : β} (run : (x >>= f) = ok v) : ∃ y, x = ok y ∧ f y = ok v := by
  cases x with
  | ret y => exact ⟨y,rfl,by simpa using run⟩
  | vis e k => simp at run
  | div => simp at run

theorem got {α : Type _} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- What a loop leaves if each round keeps an invariant and gets closer to the end. -/
theorem rounds {α β : Type} {body : α → Result (ControlFlow α β)} {keeps : α → Prop} {left : α → Nat} {post : β → Prop}
    (go : ∀ x y, keeps x → body x = ok (.cont y) → keeps y ∧ left y < left x) (stop : ∀ x r, keeps x → body x = ok (.done r) → post r) :
    ∀ x r, keeps x → loop body x = ok r → post r := by
  intro x
  induction n : left x using Nat.strongRecOn generalizing x with
  | _ n ih =>
    intro r k run
    cases first : body x with
    | ret c =>
      cases c with
      | done q =>
        rw [LoopRounds.last first] at run
        obtain rfl := got run
        exact stop _ _ k first
      | cont y =>
        rw [LoopRounds.more first] at run
        obtain ⟨k',less⟩ := go _ _ k first
        exact ih (left y) (n ▸ less) y rfl r k' run
    | vis => rw [loop.eq_def,first] at run; simp at run
    | div => rw [loop.eq_def,first] at run; simp at run

theorem indexed {α} {v : Slice α} {i : Std.Usize} {x : α} (run : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Slice.index_usize at run
  change (match v.val[i.val]? with | none => fail .arrayOutOfBounds | some x => ok x) = _ at run
  cases h : v.val[i.val]? with
  | none => rw [h] at run; simp at run
  | some y => rw [h] at run; rw [got run]

end LoopInverse
