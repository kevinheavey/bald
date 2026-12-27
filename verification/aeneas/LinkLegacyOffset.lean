import LegacyOffset
import LinkRepairStore

/-! The GNU callback conversion moves each complete pointer to the
opposite position while preserving the byte index in that pointer. -/
open Aeneas Aeneas.Std Result LinkRepair.Extracted
open LegacyOffset.legacy
namespace LinkReference.Callbacks
set_option maxHeartbeats 2200000

def reflect (size off : Nat) := size - 8 - off / 8 * 8 + off % 8

theorem outside {size off : Std.U64} (past : size.val ≤ off.val) :
    Array.impl.offset ⟨size,8#usize⟩ off = ok off := by
  rw [Array.impl.offset,ite_eq_left (show off ≥ size from past)]

-- Use the successful checked steps below to identify the wrapping results.
private theorem bothSub {x y z : Std.U64} (h : x - y = ok z) :
    x - y = ok z ∧ Std.U64.wrapping_sub x y = z := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  exact ⟨h,(UScalar.eq_equiv_bv_eq _ _).mpr e.2.2.symm⟩

private theorem bothMul {x y z : Std.U64} (h : x * y = ok z) :
    x * y = ok z ∧ Std.U64.wrapping_mul x y = z := by
  have e := UScalar.mul_equiv x y
  change x.mul y = ok z at h
  rw [h] at e
  exact ⟨h,(UScalar.eq_equiv_bv_eq _ _).mpr e.2.2.symm⟩

private theorem bothAdd {x y z : Std.U64} (h : x + y = ok z) :
    x + y = ok z ∧ Std.U64.wrapping_add x y = z := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact ⟨h,(UScalar.eq_equiv_bv_eq _ _).mpr e.2.2.symm⟩

theorem inside {size off : Std.U64} (whole : size.val % 8 = 0) (lt : off.val < size.val) :
    ∃ v, Array.impl.offset ⟨size,8#usize⟩ off = ok v ∧
      v.val = reflect size.val off.val ∧ v.val < size.val ∧
      v.val % 8 = off.val % 8 ∧ reflect size.val v.val = off.val := by
  have wide : (8#u64).val = 8 := rfl
  have small : size.val ≤ UScalar.max .U64 := by scalar_tac
  obtain ⟨last,sub,lastEq,_⟩ := returns
    (UScalar.sub_spec (x := size) (y := 8#u64) (by omega))
  obtain ⟨index,div,quot⟩ := UScalar.div_spec off (y := 8#u64) (by decide)
  obtain ⟨base,mul,start⟩ := returns
    (UScalar.mul_spec (x := index) (y := 8#u64) (by rw [quot,wide]; omega))
  rw [wide] at start quot lastEq
  obtain ⟨back,diff,pos,_⟩ := returns
    (UScalar.sub_spec (x := last) (y := base) (by omega))
  obtain ⟨byte,rem,r⟩ := returns (UScalar.rem_spec off (y := 8#u64) (by decide))
  rw [wide] at r
  obtain ⟨v,add,hv⟩ := returns
    (UScalar.add_spec (x := back) (y := byte) (by omega))
  refine ⟨v,?_,?_⟩
  · have cast : UScalar.cast .U64 8#usize = 8#u64 := by
      apply UScalar.eq_of_val_eq
      scalar_tac
    simp only [Array.impl.offset,ite_eq_right (show ¬ off ≥ size from Nat.not_le_of_gt lt),
      cast,lift,bind_ok,bothSub sub,div,bothMul mul,bothSub diff,rem,bothAdd add]
  · unfold reflect
    omega

theorem pointer {size off : Std.U64} (whole : size.val % 8 = 0)
    (lt : off.val < size.val) (aligned : off.val % 8 = 0) :
    ∃ v, Array.impl.offset ⟨size,8#usize⟩ off = ok v ∧ v.val = size.val - 8 - off.val ∧
      Array.impl.offset ⟨size,8#usize⟩ v = ok off := by
  obtain ⟨v,run,value,bound,_,back⟩ := inside whole lt
  obtain ⟨y,again,eq,_⟩ := inside whole bound
  have same : y = off := UScalar.eq_of_val_eq (eq.trans back)
  unfold reflect at value
  exact ⟨v,run,by omega,by rw [again,same]⟩

end LinkReference.Callbacks
