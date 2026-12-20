import WasmStep

/-! Bounds for the checked additions, the fixed 64 KiB allowance and
the next-power-of-two operation in the room calculation. -/
open Aeneas Aeneas.Std Result
namespace Wasm.Room

theorem allowance : (64#usize <<< 10#i32 : Result Std.Usize) = ok 65536#usize := by
  change UScalar.shiftLeft (64#usize) 10 = _
  have width : 10 < UScalarTy.Usize.numBits := by
    change 10 < System.Platform.numBits
    rcases System.Platform.numBits_eq with e|e <;> omega
  rw [UScalar.shiftLeft,ite_eq_left width]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change ((64#usize).bv <<< 10).toNat = (65536#usize).val
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change (64#usize).val * 2^10 % 2^System.Platform.numBits = (65536#usize).val
  simp only [show (64#usize).val = 64 by simp,show (65536#usize).val = 65536 by simp]
  rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide

theorem addSize (x y : Std.Usize) (fit : x.val + y.val ≤ Std.Usize.max) :
    ∃ z, Std.Usize.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have spec := Std.Usize.checked_add_bv_spec x y
  cases h : Std.Usize.checked_add x y with
  | none => rw [h] at spec; exact (not_lt.mpr fit spec).elim
  | some z => rw [h] at spec; exact ⟨z,rfl,spec.2.1⟩

def ceiling (n : Nat) := 2^((n-1).log2 + 1)

theorem nextPower (x : Std.Usize) (big : 4 < x.val) (fit : ceiling x.val ≤ Std.Usize.max) :
    ∃ z, core.num.Usize.checked_next_power_of_two x = some z ∧ z.val = ceiling x.val := by
  have eq : UScalar.ceilPow2 x.val = ceiling x.val := by
    rw [UScalar.ceilPow2,ite_eq_right (by omega)]
    rfl
  simp [core.num.Usize.checked_next_power_of_two,UScalar.checked_next_power_of_two,
    UScalar.tryMkOpt,eq]
  rw [Std.Usize.max_def,Std.Usize.numBits_def] at fit
  change ceiling x.val ≤ 2 ^ System.Platform.numBits - 1 at fit
  have pos : 0 < 2 ^ System.Platform.numBits := by positivity
  omega

theorem capacity (n : Nat) : n ≤ ceiling n := by
  have h := Nat.lt_log2_self (n := n-1)
  unfold ceiling
  omega

theorem host (n : Nat) (size : n ≤ 2^32-1) (wide : Std.Usize.max = 2^64-1) :
    ceiling (wanted n) ≤ Std.Usize.max := by
  have goal : wanted n ≤ 2^33 := by rw [wanted_eq]; omega
  have high : (wanted n-1).log2 < 33 := by
    rw [Nat.log2_lt (by unfold wanted; omega)]
    omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (wanted n-1).log2 + 1 ≤ 33 by omega)
  unfold ceiling
  omega

#print axioms allowance
#print axioms nextPower
#print axioms host
end Wasm.Room
