import Straight

/-! Loops that count up, and the slices that they change. -/
open Aeneas Aeneas.Std Result
namespace LoopRun

/-- A loop that counts up to `n` keeps an invariant that each step keeps. -/
theorem run {α β : Type} (body : α → Result (ControlFlow α β)) (n : Nat) (I : Nat → α → Prop) (Q : β → Prop)
    (step : ∀ k a, I k a → (∃ b, body a = ok (.cont b) ∧ k < n ∧ I (k + 1) b) ∨ ∃ b, body a = ok (.done b) ∧ Q b) :
    ∀ (k : Nat) (a : α), I k a → ∃ b, loop body a = ok b ∧ Q b := by
  intro k
  induction h : n - k using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    intro a i
    rcases step k a i with ⟨b,run,lt,next⟩ | ⟨b,run,q⟩
    · obtain ⟨c,rest,q⟩ := ih (n - (k + 1)) (by omega) (k + 1) rfl b next
      exact ⟨c,by rw [loop.eq_def]; simp only [run,bind_ok]; exact rest,q⟩
    · exact ⟨b,by rw [loop.eq_def]; simp only [run,bind_ok],q⟩

theorem up (i : Std.Usize) (h : i.val + 1 ≤ Std.Usize.max) : ∃ j, i + 1#usize = ok j ∧ Std.Usize.wrapping_add i 1#usize = j ∧ j.val = i.val + 1 :=
  Straight.plusSize i 1#usize h

theorem slot {T : Type} {v : Slice T} {i : Std.Usize} {x : T} (h : v.val[i.val]? = some x) :
    Slice.index_mut_usize v i = ok (x,v.set i) := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := Straight.result (Slice.index_mut_usize_spec v i lt)
  rw [run,is]

theorem peek {T : Type} {v : Slice T} {i : Std.Usize} {x : T} (h : v.val[i.val]? = some x) :
    Slice.index_usize v i = ok x := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨y,run,eq⟩ := Straight.result (Slice.index_usize_spec v i lt)
  rw [run,eq,is]

end LoopRun
