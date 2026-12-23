import Aeneas
import RunPacking

/-! Rounding up to a power of two with a mask, as Bald's `Pow2Alignment` does it. -/
open Aeneas Aeneas.Std Result
namespace AlignUp
open RunPacking (up)

/-- The type invariant of `Pow2Alignment`: only its checked constructors make one. -/
def Power (a : Std.U64) : Prop := ∃ k < 64, a.val = 2^k

theorem Power.pos {a : Std.U64} (h : Power a) : 0 < a.val := by
  obtain ⟨k,_,h⟩ := h
  rw [h]
  exact Nat.two_pow_pos k

private theorem clear (x m : BitVec 64) (k : Nat) (h : m.toNat = 2^k - 1) :
    (x &&& ~~~m).toNat = x.toNat / 2^k * 2^k := by
  have same : x &&& ~~~m = (x >>> k) <<< k := by
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    have bit : m.getLsbD i = decide (i < k) := by
      rw [BitVec.getLsbD,h,Nat.testBit_two_pow_sub_one]
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,bit,lt]
    by_cases low : i < k
    · simp [low]
    · simp [low,Nat.add_sub_cancel' (Nat.le_of_not_lt low)]
  rw [same,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) x.isLt)

/-- The mask of `a` clears what the padding added too much. -/
theorem masked {a x m y : Std.U64} (h : Power a) (mv : m.val = a.val - 1) (sum : y.val = x.val + m.val) :
    (y &&& ~~~m).val = up a.val x.val := by
  obtain ⟨k,_,pow⟩ := h
  have low : (y &&& ~~~m).val = y.val / 2^k * 2^k := clear y.bv m.bv k (by change m.val = _; omega)
  rw [low]
  unfold up
  rw [← pow,sum,mv]

/-- `is_power_of_two` decides the invariant. -/
theorem power_iff (a : Std.U64) : a.val.isPowerOfTwo ↔ Power a := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_,h⟩
    have := a.hBounds
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by rw [← h]; scalar_tac)
  · rintro ⟨k,_,h⟩
    exact ⟨k,h⟩

/-- Rounding up fails only if the padded offset does not fit in 64 bits. -/
theorem checked {a x m : Std.U64} (h : Power a) (mv : m.val = a.val - 1) :
    ((Std.U64.checked_add x m).map fun y => (y &&& ~~~m).val) =
      if x.val + (a.val - 1) < 2^64 then some (up a.val x.val) else none := by
  have sum := Std.U64.checked_add_bv_spec x m
  cases e : Std.U64.checked_add x m with
  | none =>
    rw [e] at sum
    rw [ite_eq_right (by simp only at sum; scalar_tac)]
    rfl
  | some y =>
    rw [e] at sum
    simp only at sum
    rw [ite_eq_left (by have := y.hBounds; scalar_tac),Option.map_some,masked h mv sum.2.1]

/-- Of two powers of two, the smaller divides the larger. -/
theorem Power.dvd {a b : Std.U64} (ha : Power a) (hb : Power b) (le : a.val ≤ b.val) : a.val ∣ b.val := by
  obtain ⟨j,_,ha⟩ := ha
  obtain ⟨k,_,hb⟩ := hb
  rw [ha,hb] at le ⊢
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp le)

end AlignUp
