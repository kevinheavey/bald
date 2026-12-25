import Aeneas
/-! What holds of everything that a program returns, path by path. -/
open Aeneas Aeneas.Std Result
namespace AllPaths
variable {α β : Type}

/-- Whatever the call returns has the property. -/
def Every (m : Result α) (P : α → Prop) : Prop := ∀ r, m = ok r → P r

theorem Every.value {P : α → Prop} {x : α} (h : P x) : Every (ok x) P := fun r e => by
  rw [ok.injEq] at e
  exact e ▸ h

theorem Every.imp {P Q : α → Prop} {m : Result α} (h : Every m P) (more : ∀ r, P r → Q r) : Every m Q := fun r run => more r (h r run)

theorem Every.step {P : α → Prop} {m : Result β} {k : β → Result α} (rest : ∀ x, m = ok x → Every (k x) P) : Every (Bind.bind m k) P := by
  intro r run
  have : ∃ x, m = ok x ∧ k x = ok r := by cases m <;> simp_all
  obtain ⟨x,first,run⟩ := this
  exact rest x first r run

/-- The same if it is known what the first step returns. -/
theorem Every.known {P : α → Prop} {m : Result β} {k : β → Result α} {x : β} (run : m = ok x) (rest : Every (k x) P) : Every (Bind.bind m k) P := by
  rw [run]
  exact fun r go => rest r ((bind_tc_ok x k).symm.trans go)

theorem Every.either {P : α → Prop} {c : Prop} [Decidable c] {a b : Result α} (x : c → Every a P) (y : ¬c → Every b P) : Every (if c then a else b) P := by
  by_cases h : c
  · rw [ite_eq_left h]; exact x h
  · rw [ite_eq_right h]; exact y h

/-- Go through all paths of a program. What is left are the claims about the values at their ends. -/
macro "every_path" : tactic =>
  `(tactic| repeat' first
      | with_reducible exact Every.value rfl
      | with_reducible refine Every.value ?_
      | with_reducible_and_instances refine Every.step fun _ _ => ?_
      | with_reducible_and_instances refine Every.either (fun _ => ?_) (fun _ => ?_)
      | dsimp only [Aeneas.Std.uncurry]
      | split)

end AllPaths
