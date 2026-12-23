import PartialLoop

/-! That a computation returns. `Ends m p` is the total version of `Gives`: it
excludes a failure and a loop that runs forever. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace PartialLoop

/-- This computation returns a value with the property. -/
def Ends {α : Type} (m : Result α) (post : α → Prop) : Prop := ∃ x, m = ok x ∧ post x

theorem Ends.ret {α : Type} {x : α} {post : α → Prop} (h : post x) : Ends (ok x) post := ⟨x,rfl,h⟩

theorem Ends.step {α β : Type} {m : Result α} {f : α → Result β} {mid : α → Prop} {post : β → Prop}
    (h : Ends m mid) (next : ∀ x, mid x → Ends (f x) post) : Ends (m >>= f) post := by
  obtain ⟨x,run,hx⟩ := h
  obtain ⟨y,run',hy⟩ := next x hx
  exact ⟨y,by simp [run,run'],hy⟩

theorem Ends.imp {α : Type} {m : Result α} {p q : α → Prop} (h : Ends m p) (weaker : ∀ x, p x → q x) : Ends m q := by
  obtain ⟨x,run,hx⟩ := h
  exact ⟨x,run,weaker x hx⟩

/-- What is known of any result holds of the one that there is. -/
theorem Ends.gives {α : Type} {m : Result α} {p q : α → Prop} (h : Ends m p) (g : Gives m q) : Ends m fun x => p x ∧ q x := by
  obtain ⟨x,run,hx⟩ := h
  exact ⟨x,run,hx,g x run⟩

/-- The two halves of a total statement. -/
theorem Gives.ends {α : Type} {m : Result α} {p : α → Prop} (g : Gives m p) (h : Ends m fun _ => True) : Ends m p :=
  (h.gives g).imp fun _ x => x.2

/-- A loop ends if each round returns and leaves less to do. -/
theorem Ends.loops {α β : Type} {body : α → Result (ControlFlow α β)} (inv : α → Prop) (left : α → Nat) {post : β → Prop}
    (step : ∀ x, inv x → Ends (body x) fun r => match r with | cont y => inv y ∧ left y < left x | done y => post y) {x : α}
    (start : inv x) : Ends (loop body x) post := by
  generalize size : left x = n
  induction n using Nat.strongRecOn generalizing x with
  | _ n ih =>
    subst size
    obtain ⟨r,run,rest⟩ := step x start
    rw [loop.eq_1]
    cases r with
    | cont y => simpa [run] using ih _ rest.2 rest.1 rfl
    | done y => exact ⟨y,by simp [run],rest⟩

#print axioms Ends.loops
end PartialLoop
