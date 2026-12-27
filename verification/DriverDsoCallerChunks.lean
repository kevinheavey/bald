import Std

/-! The exact-key branch of `collect_dso_definitions` assigns half-open
ranges of key positions to `flat_map_iter`. Concatenation in chunk order
covers each position once, including the last, possibly short range.
Positions are independent of the record indices supplied by the reader. -/
namespace DriverDsoCaller

def chunk (n c : Nat) : List Nat :=
  List.range' (c * 1024) (min n ((c + 1) * 1024) - c * 1024)

/-- Under the stated 64-bit size bound the endpoints fit even *before* the
upper endpoint is clamped to `n`. This includes the unchecked build. -/
theorem chunk_bounds {n c : Nat} (hn : n ≤ 2^63 - 1) (hc : c < (n + 1023) / 1024) :
    c * 1024 < n ∧ c + 1 < 2^64 ∧ (c + 1) * 1024 < 2^64 := by
  omega

private theorem prefix_chunks (n k : Nat) (hk : k ≤ (n + 1023) / 1024) :
    (List.range k).flatMap (chunk n) = List.range' 0 (min n (k * 1024)) := by
  induction k with
  | zero => simp
  | succ c ih =>
    have h : c * 1024 ≤ n := by omega
    rw [List.range_succ, List.flatMap_append, ih (by omega), Nat.min_eq_right h]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, chunk]
    have join := List.range'_append_1 (s := 0) (m := c * 1024)
      (n := min n ((c + 1) * 1024) - c * 1024)
    rw [Nat.zero_add, Nat.add_sub_of_le (by omega)] at join
    exact join

theorem chunks (n : Nat) :
    (List.range ((n + 1023) / 1024)).flatMap (chunk n) = List.range n := by
  rw [prefix_chunks _ _ (Nat.le_refl _), Nat.min_eq_left (by omega), List.range_eq_range']

#print axioms chunks
#print axioms chunk_bounds

end DriverDsoCaller
