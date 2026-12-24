import Aeneas
import FirstUses
/-! `Vec::retain` with a predicate that remembers what it has seen. -/
open Aeneas Aeneas.Std Result
namespace KeepFirst
open FirstUses
variable {T F : Type} [DecidableEq T]

/-- The predicate `pred` with memory `f`, which holds `seen`, keeps what is new. `known` is what it can be asked. -/
structure Remembers (pred : core.ops.function.FnMut F T Bool) (known : T → Prop) (holds : F → List T → Prop) : Prop where
  call : ∀ f seen x, known x → holds f seen → ∃ g, pred.call_mut f x = ok (decide (x ∉ seen),g) ∧ holds g (if x ∈ seen then seen else x::seen)

theorem retains {pred : core.ops.function.FnMut F T Bool} {known : T → Prop} {holds : F → List T → Prop} (h : Remembers pred known holds) :
    ∀ (l : List T) (f : F) (seen : List T), (∀ x ∈ l, known x) → holds f seen → alloc.vec.retainList pred f l = ok (fresh seen l)
  | [], _, _, _, _ => rfl
  | x::l, f, seen, all, now => by
    obtain ⟨g,run,next⟩ := h.call f seen x (all x List.mem_cons_self) now
    rw [alloc.vec.retainList,run,fresh_cons]
    have rest := retains h l g _ (fun y m => all y (List.mem_cons_of_mem _ m)) next
    by_cases old : x ∈ seen <;> simp only [old,ite_true,ite_false,not_true_eq_false,not_false_eq_true,decide_true,decide_false] at rest ⊢ <;>
      simp [rest]

theorem fresh_length : ∀ (l seen : List T), (fresh seen l).length ≤ l.length
  | [], _ => Nat.le_refl _
  | x::l, seen => by
    rw [fresh_cons]
    split
    · exact Nat.le_succ_of_le (fresh_length l seen)
    · exact Nat.succ_le_succ (fresh_length l _)

/-- A vector that keeps only what is new. -/
theorem vector {pred : core.ops.function.FnMut F T Bool} {known : T → Prop} {holds : F → List T → Prop} (h : Remembers pred known holds)
    (v : alloc.vec.Vec T) (f : F) (all : ∀ x ∈ v.val, known x) (start : holds f []) :
    ∃ w, alloc.vec.Vec.retain pred v f = ok w ∧ w.val = firsts v.val := by
  unfold alloc.vec.Vec.retain
  rw [retains h v.val f [] all start]
  have := (fresh_length v.val []).trans v.property
  exact ⟨_,by simp only [bind_ok,bind_tc_ok,this,dite_true]; rfl,by simp [firsts]⟩

end KeepFirst
