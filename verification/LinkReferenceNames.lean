import LinkObjects

/-! ELF names are byte strings. A local symbol's spelling, including an
empty name on STT_SECTION, has no bearing on its identity. -/
namespace LinkObjects

private def digits : List Nat → Nat
  | [] => 0
  | b :: bs => digits bs * 257 + b + 1

private theorem reverse_key (xs : List Nat) : key xs.reverse = digits xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,digits,← ih]
    simp [key]

private theorem digits_bound {xs : List Nat} (small : ∀ b ∈ xs, b < 256) :
    digits xs < 257^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [List.forall_mem_cons] at small
    have bound := ih small.2
    rw [digits,List.length_cons,Nat.pow_succ]
    omega

private theorem digits_unique {xs ys : List Nat}
    (left : ∀ b ∈ xs, b < 256) (right : ∀ b ∈ ys, b < 256)
    (same : digits xs = digits ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [digits]
  | cons x xs ih =>
    cases ys with
    | nil => simp [digits] at same
    | cons y ys =>
      rw [List.forall_mem_cons] at left right
      rw [digits,digits] at same
      have head : x = y := by omega
      rw [head,ih left.2 right.2 (by omega)]

theorem key_unique {xs ys : List Nat}
    (left : ∀ b ∈ xs, b < 256) (right : ∀ b ∈ ys, b < 256) (same : key xs = key ys) :
    xs = ys := by
  have eq : xs.reverse = ys.reverse := by
    apply digits_unique (by simpa using left) (by simpa using right)
    simpa [← reverse_key] using same
  simpa using congrArg List.reverse eq

theorem external_key {xs : List Nat} (small : ∀ b ∈ xs, b < 256)
    (short : xs.length < 128) : key xs < firstLocal := by
  have limit := digits_bound (xs := xs.reverse) (by simpa using small)
  rw [← reverse_key,List.reverse_reverse,List.length_reverse] at limit
  exact Nat.lt_of_lt_of_le limit (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt short))

theorem separate_names {xs : List Nat} (small : ∀ b ∈ xs, b < 256)
    (short : xs.length < 128) (file index : Nat) : key xs ≠ localKey file index := by
  have bound := external_key small short
  unfold localKey
  omega

theorem local_unique {file other i j : Nat} (left : i < 2^32) (right : j < 2^32) :
    localKey file i = localKey other j ↔ file = other ∧ i = j := by
  unfold localKey
  omega

end LinkObjects
