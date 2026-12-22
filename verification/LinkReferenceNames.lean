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

/-- Restore the spelling used by the lazy archive name table. -/
def bytesOfKey (k : Nat) (tail : List Nat := []) : List Nat :=
  if k = 0 then tail else
    bytesOfKey (k/257) ((k%257-1) :: tail)
termination_by k
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem restore (xs : List Nat) (small : ∀ x ∈ xs, x < 256) (tail : List Nat) :
    bytesOfKey (digits xs) tail = xs.reverse ++ tail := by
  induction xs generalizing tail with
  | nil => rw [digits,bytesOfKey]; simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at small
    rw [digits,bytesOfKey,ite_eq_right (by omega)]
    rw [show (digits xs * 257 + x + 1) / 257 = digits xs by omega,
        show (digits xs * 257 + x + 1) % 257 - 1 = x by omega,ih small.2]
    simp

theorem bytes_of_key {xs : List Nat} (small : ∀ x ∈ xs, x < 256) :
    bytesOfKey (key xs) = xs := by
  simpa [← reverse_key] using restore xs.reverse (by simpa) []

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
    (nonempty : xs ≠ []) : external (key xs) = true := by
  have h : xs.reverse ≠ [] := by simpa
  have rev : ∀ b ∈ xs.reverse, b < 256 := by simpa
  have eq : key xs = digits xs.reverse := by rw [← reverse_key,List.reverse_reverse]
  rw [eq]
  generalize xs.reverse = ys at h rev ⊢
  cases ys with
  | nil => contradiction
  | cons b bs =>
    rw [List.forall_mem_cons] at rev
    rw [external,digits,bne_iff_ne]
    rw [Nat.add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (show b+1 < 257 by omega)]
    omega

theorem local_key (file index : Nat) : external (localKey file index) = false := by
  simp [external,localKey]

theorem separate_names {xs : List Nat} (small : ∀ b ∈ xs, b < 256)
    (file index : Nat) : key xs ≠ localKey file index := by
  by_cases nil : xs = []
  · subst xs
    exact Ne.symm (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (by decide : 0 < 257)))
  intro h
  have bound := external_key small nil
  rw [h,local_key] at bound
  contradiction

theorem local_unique {file other i j : Nat} (left : i < 2^32) (right : j < 2^32) :
    localKey file i = localKey other j ↔ file = other ∧ i = j := by
  unfold localKey
  rw [Nat.mul_right_cancel_iff (by decide : 0 < 257),Nat.add_right_cancel_iff]
  omega

end LinkObjects
