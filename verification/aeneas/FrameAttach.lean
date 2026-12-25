import FrameRoom

/-! What the layout does with the collected unwind records when it makes room for them. `attach_eh_frame` can change the number of rows and
the kind of the search table, and nothing else about the records. `FrameRooms` says which sections it makes. -/
open Aeneas Aeneas.Std Result
open bald_layout_unwind bald_eh_frame_policy bald_layout_merge_types bald_layout_script_types
namespace FrameAttach
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem bound {α β : Type} {m : Result α} {k : α → Result β} {r : β} (run : (m >>= k) = ok r) : ∃ x, m = ok x ∧ k x = ok r := by
  revert run; cases m <;> simp

theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- What holds if a run succeeds. -/
def Ends {α : Type} (P : α → Prop) (r : Result α) : Prop := ∀ x, r = ok x → P x

theorem ends_bind {α β : Type} {P : β → Prop} {m : Result α} {f : α → Result β} (h : ∀ y, m = ok y → Ends P (f y)) : Ends P (m >>= f) := by
  intro x run
  obtain ⟨y,e,rest⟩ := bound run
  exact h y e x rest
theorem ends_ok {α : Type} {P : α → Prop} {x : α} (h : P x) : Ends P (ok x) := fun y e => by simp only [ok.injEq] at e; exact e ▸ h
theorem ends_pair {α β γ : Type} {P : γ → Prop} {m : Result (α × β)} {f : α × β → Result γ} (h : ∀ a b, m = ok (a,b) → Ends P (f (a,b))) :
    Ends P (m >>= f) := ends_bind fun y e => h y.1 y.2 e
theorem ends_if {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : Result α} (yes : c → Ends P a) (no : ¬c → Ends P b) :
    Ends P (if c then a else b) := by split; exact yes ‹_›; exact no ‹_›
theorem ends_eq {α : Type} {P : α → Prop} {r : Result α} (h : Ends P r) {x} (run : r = ok x) : P x := h x run

/-- A walk through all branches of a run. -/
macro "walk" : tactic => `(tactic| repeat' first | (refine ends_pair fun _ _ _ => ?_) | (refine ends_bind fun _ _ => ?_) | (refine ends_if (fun _ => ?_) fun _ => ?_) | refine ends_ok ?_)

/-- **Making room keeps the records**: their fragments, their size and their place are those of the collector. -/
theorem keeps {out out' : OutSecs } {eh eh' : EhFrames } {hdr lld : Bool} {names} {count : Option Std.Usize} {secs}
    (run : attach_eh_frame out eh hdr lld names count = ok (secs,out',eh')) : settle eh count = ok eh' := by
  refine ends_eq (P := fun r : _ × OutSecs  × EhFrames  => settle eh count = ok r.2.2) ?_ run
  unfold attach_eh_frame
  refine ends_bind fun e settled => ends_bind fun two is => ?_
  have same : two.1 = e := by
    refine ends_eq (P := fun r : EhFrames  × Bool => r.1 = e) ?_ is
    walk <;> rfl
  obtain ⟨e₂,empty⟩ := two
  cases same
  walk <;> exact settled

#print axioms keeps
end FrameAttach
