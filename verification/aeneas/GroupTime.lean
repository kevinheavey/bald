import GroupTrack

/-! The times of the notes about group passes: when a file is read, and which look can serve its references first. -/
open LinkResolve
namespace GroupTrack
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {size : Nat → Nat} {gives : Nat → Place → Prop}

/-- The next look is after this one. -/
theorem next_later {now : Due} {x : Place} (inside : x.shelf < size x.unit) (ahead : now.unit ≤ x.unit) : now.Lt (now.next (size x.unit) x) := by
  unfold Due.next
  split
  · rename_i u
    split
    · unfold Due.Lt; dsimp only; split <;> omega
    · rename_i s
      have pos : 0 < size x.unit := by omega
      have low := Nat.mod_lt now.visit pos
      have ne : (x.shelf + size x.unit - now.visit % size x.unit) % size x.unit ≠ 0 := by
        rcases Nat.lt_or_ge x.shelf (now.visit % size x.unit) with h | h
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show x.shelf + size x.unit - now.visit % size x.unit = (x.shelf - now.visit % size x.unit) + size x.unit by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      unfold Due.Lt; dsimp only; omega
  · unfold Due.Lt; dsimp only; omega

/-- If the scan comes to `x` before every other member with the name, then no look after `now` serves the name before the next one at `x`. -/
theorem first_next {k : Nat} {now : Due} {p x : Place} (at_ : now.At (size p.unit) p) (inside : ∀ y, gives k y → y.shelf < size y.unit) (gx : gives k x)
    (soon : ∀ y, gives k y → y = x ∨ Ahead (some p) x y) : First size gives k now (now.next (size x.unit) x) := by
  intro y u gy later reach
  rcases soon y gy with rfl | soon
  · exact Due.next_self (inside _ gy) later reach
  by_cases unit : x.unit = y.unit
  swap
  · -- The scan is done with one unit before it comes to the next.
    unfold Ahead at soon
    rw [ite_eq_right (by omega)] at soon
    obtain ⟨a1, a2, a3⟩ := at_
    obtain ⟨r1, r2, r3⟩ := reach
    have hx := inside _ gx
    have hy := inside _ gy
    simp only [Sooner, Place.group, Place.Lt] at soon
    unfold Due.Lt at later ⊢
    unfold Due.next
    split
    · split <;> dsimp only <;> split at soon <;> split at soon <;> (try split at soon) <;> (try split at soon) <;> omega
    · dsimp only; split at soon <;> split at soon <;> (try split at soon) <;> (try split at soon) <;> omega
  · unfold Ahead at soon
    rw [← unit] at reach
    by_cases here : now.unit = x.unit
    swap
    · -- A look in a later unit.
      obtain ⟨a1, a2, a3⟩ := at_
      obtain ⟨r1, r2, r3⟩ := reach
      have low := Nat.mod_le u.visit (size x.unit)
      have hx := inside _ gx
      simp only [Sooner, Place.group, Place.Lt, Place.Turn] at soon
      unfold Due.next
      rw [ite_eq_right (fun e => here e.symm)]
      unfold Due.Lt at later ⊢
      dsimp only
      split at soon <;> split at soon <;> (try split at soon) <;> (try split at soon) <;> (try split at soon) <;> omega
    have at_ : now.At (size x.unit) p := by rw [← here, at_.1]; exact at_
    by_cases shelf : x.shelf = y.shelf
    · rw [ite_eq_left ⟨unit, shelf⟩] at soon
      exact Due.next_turn at_ (inside _ gx) soon later reach unit shelf
    · rw [ite_eq_right (fun h => shelf h.2)] at soon
      exact Due.next_first at_ (inside _ gx) (by rw [unit]; exact inside _ gy) soon (fun lt => Due.lt_irrefl _ (Due.lt_trans later lt)) reach fun _ => shelf

/-- The time of a look at `x` in pass `p`. -/
theorem pass_at {x : Place} (inside : x.shelf < size x.unit) (p sweep row : Nat) : pass size ⟨x.unit, p * size x.unit + x.shelf, sweep, row⟩ = p := by
  unfold pass
  dsimp only
  have pos : 0 < size x.unit := by omega
  rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt inside, Nat.add_zero]

/-- Only the unit and the pass of a time matter to the notes. -/
theorem event_same {t u : Due} (unit : t.unit = u.unit) (same : pass size t = pass size u) (es : List (Nat × Event)) (s : Notes) :
    es.foldl (Notes.event size t) s = es.foldl (Notes.event size u) s := by
  congr 1
  funext s ⟨k, e⟩
  cases e <;> simp [Notes.event, Notes.strong, unit, same]
#print axioms first_next
end GroupTrack
