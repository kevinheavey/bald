import RelrObjects

/-! Validate the last ELF string code unit without building an
integer as wide as an input-controlled sh_entsize. -/
namespace LinkStringUnits
open Relr Relr.Elf Relr.Elf.Objects

def allZero (b : ByteArray) (p : Nat) : Nat → Bool
  | 0 => true
  | n+1 => if bytes b (p+n) = 0 then allZero b p n else false

theorem allZero_iff (b : ByteArray) (p n : Nat) :
    allZero b p n = true ↔ ∀ i < n, bytes b (p+i) = 0 := by
  induction n with
  | zero => simp [allZero]
  | succ n ih =>
    rw [allZero]
    split
    · rw [ih]
      refine ⟨?_,fun h i lt => h i (Nat.lt_succ_of_lt lt)⟩
      intro h i lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with old | rfl
      · exact h i old
      · assumption
    · rename_i last
      exact ⟨by simp, fun h => False.elim (last (h n (Nat.lt_succ_self _)))⟩

private theorem zero_value (xs : List Nat) :
    value xs = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih => simp [value,Nat.mul_eq_zero,ih]

theorem number_zero_iff (b : ByteArray) (p n : Nat) :
    number b p n = 0 ↔ ∀ i < n, bytes b (p+i) = 0 := by
  simp [number,Store.read,zero_value]

def terminated (b : ByteArray) (s : Section) :=
  s.size == 0 || (s.stride ≤ s.size && allZero b (s.start+s.size-s.stride) s.stride)

theorem terminated_iff (b : ByteArray) (s : Section) :
    terminated b s = true ↔ s.size = 0 ∨
      s.stride ≤ s.size ∧ number b (s.start+s.size-s.stride) s.stride = 0 := by
  simp [terminated,allZero_iff,number_zero_iff]

end LinkStringUnits
