import Aeneas

/-! Relate the bit masks used by memory placement and reservations to
rounding in the natural numbers. In particular the next multiple can lie
outside the address space even when the current position is valid. -/
open Aeneas Aeneas.Std Result
namespace Wasm.Room

def aligned (x k : Nat) := UScalar.roundUp x (2^k)

theorem after (x k : Nat) : x ≤ aligned x k :=
  (UScalar.roundUp_spec x _ (by positivity)).1

theorem fixed (x k : Nat) (good : 2^k ∣ x) : aligned x k = x :=
  Nat.le_antisymm ((UScalar.roundUp_spec x _ (by positivity)).2.2 _ good (by omega)) (after x k)

theorem masked (x mask : Std.U64) (k : Nat) (cover : mask.val = 2^k - 1) :
    (x &&& ~~~ mask).val = 2^k * (x.val / 2^k) := by
  have eq : x.bv &&& ~~~mask.bv = (x.bv >>> k) <<< k := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have bit : mask.bv[i] = decide (i < k) := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change mask.val.testBit i = _
      rw [cover,Nat.testBit_two_pow_sub_one]
    rw [BitVec.getElem_and,BitVec.getElem_not,bit,BitVec.getElem_shiftLeft]
    by_cases lo : i < k
    · simp [lo]
    · simp only [decide_eq_false lo,Bool.not_false,Bool.and_true,Bool.true_and]
      rw [BitVec.getElem_eq_testBit_toNat,BitVec.getElem_eq_testBit_toNat,BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow,Nat.testBit_div_two_pow,Nat.sub_add_cancel (by omega)]
  change (x.bv &&& ~~~mask.bv).toNat = _
  rw [eq,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,Nat.mul_comm (2^k),Nat.mod_eq_of_lt]
  · rfl
  · exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.bv.isLt

theorem overflowAlign (x k : Nat) (width : k ≤ 64)
    (over : 2^64 ≤ x + (2^k - 1)) : 2^64 ≤ aligned x k := by
  have pos : 0 < 2^k := by positivity
  have divide : 2^k ∣ (2:Nat)^64 := pow_dvd_pow _ width
  obtain ⟨m,eq⟩ := divide
  rw [aligned,UScalar.roundUp,eq,Nat.mul_le_mul_left_iff (by positivity),
    Nat.le_div_iff_mul_le (by positivity),Nat.mul_comm,← eq]
  omega

theorem shifted (p : Std.U32) :
    (Std.U64.checked_shl 1#u64 p = none ∧ 64 ≤ p.val) ∨
    ∃ d, Std.U64.checked_shl 1#u64 p = some d ∧ d.val = 2^p.val ∧ p.val < 64 := by
  have h := UScalar.checked_shl_spec (1#u64) p
  unfold Std.U64.checked_shl
  cases e : UScalar.checked_shl 1#u64 p with
  | none =>
    rw [e] at h
    exact .inl ⟨rfl,by simpa using h⟩
  | some d =>
    rw [e] at h
    have pos : p.val < 64 := by simpa using h.1
    have b : 2^p.val < 2^64 := by exact Nat.pow_lt_pow_right (by decide) pos
    refine .inr ⟨d,rfl,?_,pos⟩
    simpa only [UScalarTy.U64_numBits_eq,show (1#u64).val = 1 by rfl,one_mul,Nat.mod_eq_of_lt b]
      using h.2.2

#print axioms masked
#print axioms shifted
end Wasm.Room
