import Std

/-! The reset in Rest::before_numbers skips globals created by take_bounds.
The input list can include stale IDs. Its entries describe ranks at gather
time and need not describe ranks at publication. -/
namespace DriverUndefinedCopy

/-- All old positions survive, even if assignment has defined their names.
New positions start at the reset cursor, with no holes or repetitions. -/
theorem rangeFacts {old ids : List Nat} {merged first stop : Nat}
    (before : ∀ i ∈ old, i < merged) (unique : old.Nodup)
    (bounds : merged ≤ first) (grown : first ≤ stop)
    (append : ids = old ++ List.range' first (stop - first)) :
    (∀ i ∈ ids, i < stop) ∧ ids.Nodup ∧
    (∀ (p i : Nat), old[p]? = some i → ids[p]? = some i) ∧
    (∀ i, i ∈ ids ↔ i ∈ old ∨ first ≤ i ∧ i < stop) ∧
    (ids = old ++ List.range' merged (stop - merged) ↔ first = merged) := by
  subst ids
  have mem (i : Nat) : i ∈ old ++ List.range' first (stop - first) ↔
      i ∈ old ∨ first ≤ i ∧ i < stop := by
    rw [List.mem_append,List.mem_range'_1]
    apply or_congr_right
    omega
  refine ⟨?_,?_,?_,mem,?_⟩
  · intro i h
    rcases (mem i).mp h with h | h
    · have := before i h
      omega
    · exact h.2
  · apply List.nodup_append.mpr
    refine ⟨unique,List.nodup_range',?_⟩
    intro i h j k eq
    subst j
    have := before i h
    have := (List.mem_range'_1.mp k).1
    omega
  · intro p i h
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1,h]
  · constructor
    · intro h
      have := congrArg List.length h
      simp only [List.length_append,List.length_range'] at this
      omega
    · rintro rfl
      rfl

#print axioms rangeFacts
end DriverUndefinedCopy
