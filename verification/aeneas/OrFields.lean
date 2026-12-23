import Straight

/-! Words put together with shifts and ORs, as sums. Each lemma takes the
fields from the lowest bit up. -/
open Aeneas Aeneas.Std Result
namespace OrFields

/-- A field above all the bits so far. -/
theorem above {n : Nat} (a b : BitVec n) (k : Nat) (low : a.toNat < 2 ^ k) (high : 2 ^ k * b.toNat < 2 ^ n) :
    (a ||| b <<< k).toNat = a.toNat + 2 ^ k * b.toNat := by
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mul_comm b.toNat,Nat.mod_eq_of_lt high,
    Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt low,Nat.add_comm]

/-- A field at the bottom of an empty word. -/
theorem mask {n : Nat} (a m : BitVec n) (k : Nat) (is : m.toNat = 2 ^ k - 1) : (a &&& m).toNat = a.toNat % 2 ^ k := by
  rw [BitVec.toNat_and,is,Nat.and_two_pow_sub_one_eq_mod]

theorem high {n : Nat} (a : BitVec n) (k : Nat) : (a >>> k).toNat = a.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

/-- Two fields above a first one. -/
theorem three {n : Nat} (a b c : BitVec n) (i j : Nat) (ha : a.toNat < 2 ^ i) (hb : a.toNat + 2 ^ i * b.toNat < 2 ^ j)
    (hj : 2 ^ j < 2 ^ n) (hc : 2 ^ j * c.toNat < 2 ^ n) :
    (a ||| b <<< i ||| c <<< j).toNat = a.toNat + 2 ^ i * b.toNat + 2 ^ j * c.toNat := by
  have first := above a b i ha (by omega)
  rw [above _ c j (by rw [first]; exact hb) hc,first]

theorem shrU64By (x : Std.U64) (s : Std.U32) (h : s.val < 64) : Std.U64.wrapping_shr x s = ⟨x.bv >>> s.val⟩ :=
  (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.ushiftRight (Nat.mod_eq_of_lt h))

theorem nonzero (x : BitVec 64) : ((⟨x⟩ : Std.U64) != 0#u64) = decide (x.toNat ≠ 0) := by
  by_cases h : x.toNat = 0
  · have : (⟨x⟩ : Std.U64) = 0#u64 := UScalar.eq_of_val_eq h
    simp [this,h]
  · have : (⟨x⟩ : Std.U64) ≠ 0#u64 := fun e => h (congrArg UScalar.val e)
    simp [this,h]

/-- Values without a common bit add up. -/
theorem apart {n : Nat} (x y : BitVec n) (h : x &&& y = 0#n) : (x ||| y).toNat = x.toNat + y.toNat := by
  rw [← BitVec.add_eq_or_of_and_eq_zero x y h,BitVec.toNat_add_of_and_eq_zero h]

/-- A mask and its complement cut a value in two. -/
theorem cut {n : Nat} (x m : BitVec n) : (x &&& ~~~m).toNat + (x &&& m).toNat = x.toNat := by
  rw [← apart]
  · congr 1; ext i; simp only [BitVec.getElem_or,BitVec.getElem_and,BitVec.getElem_not]
    cases x[i] <;> cases m[i] <;> rfl
  · ext i; simp only [BitVec.getElem_and,BitVec.getElem_not,BitVec.getElem_zero]
    cases x[i] <;> cases m[i] <;> rfl

/-- Put a value in the field that a mask cleared. -/
theorem refill {n : Nat} (x m y : BitVec n) (h : y &&& m = y) : (x &&& ~~~m ||| y).toNat = (x &&& ~~~m).toNat + y.toNat := by
  apply apart
  rw [← h]; ext i; simp only [BitVec.getElem_and,BitVec.getElem_not,BitVec.getElem_zero]
  cases x[i] <;> cases m[i] <;> simp

end OrFields
