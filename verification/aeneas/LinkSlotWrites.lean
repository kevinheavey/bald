import Aeneas

/-! The two arrays can start with unrelated contents. Each iteration
extends the initialized prefix by one, leaving every earlier slot alone. -/
open Aeneas Aeneas.Std
namespace LinkReference.Slots

structure Written {α : Type} (before after : Slice α) (first : Nat) (expected : Nat → α) : Prop where
  length : after.val.length = before.val.length
  kept : ∀ i, i < first → after.val[i]? = before.val[i]?
  set : ∀ i, first ≤ i → i < before.val.length → after.val[i]? = some (expected i)

namespace Written

variable {α : Type} {before after : Slice α} {expected : Nat → α}

theorem done (s : Slice α) (expected : Nat → α) :
    Written s s s.val.length expected :=
  ⟨rfl, fun _ _ => rfl, fun _ le lt => False.elim (Nat.not_lt_of_ge le lt)⟩

theorem store {i : Std.Usize} (inside : i.val < before.val.length)
    (tail : Written (before.set i (expected i.val)) after (i.val + 1) expected) :
    Written before after i.val expected := by
  refine ⟨by simpa using tail.length, ?_, ?_⟩
  · intro j lt
    rw [tail.kept j (by omega)]
    simp [Nat.ne_of_gt lt]
  · intro j le lt
    rcases le.eq_or_lt with eq | gt
    · subst j
      rw [tail.kept _ (Nat.lt_succ_self _)]
      simp [inside]
    · exact tail.set j gt (by simpa using lt)

end Written
end LinkReference.Slots
