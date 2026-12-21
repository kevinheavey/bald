import LinkOccIdentity

/-! The high half stores the number. The low half is cleared for
an original occurrence and preserved for a side-table occurrence. -/
open Aeneas Aeneas.Std Result OccData
namespace LinkReference.Occurrence
set_option maxHeartbeats 2600000

def high (id : Std.U32) : Std.U64 := ⟨(core.convert.num.FromU64U32.from id).bv <<< 32⟩

def both (lo id : Std.U32) : Std.U64 := UScalar.cast .U64 lo ||| high id

theorem shifted (id : Std.U32) :
    core.convert.num.FromU64U32.from id <<< 32#i32 = ok (high id) := rfl

theorem high_value (id : Std.U32) : (high id).val = id.val * 2^32 := by
  change ((core.convert.num.FromU64U32.from id).bv <<< 32).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change (core.convert.num.FromU64U32.from id).val * 2^32 % 2^64 = _
  rw [core.convert.num.FromU64U32.from_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]

theorem keep (index : Std.U32) :
    UScalar.cast .U64 index &&& core.convert.num.FromU64U32.from core.num.U32.MAX =
      UScalar.cast .U64 index := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  change (UScalar.cast .U64 index).val &&& (2^32 - 1) = _
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by scalar_tac)

theorem parts (lo id : Std.U32) :
    (both lo id).val / 2^32 = id.val ∧ UScalar.cast .U32 (both lo id) = lo := by
  have low : (UScalar.cast .U64 lo).val = lo.val := by scalar_tac
  have fit : lo.val < 2^32 := lo.bv.isLt
  constructor
  · rw [both,UScalar.val_or,Nat.or_div_two_pow,low,Nat.div_eq_of_lt fit,Nat.zero_or,
      high_value,Nat.mul_div_cancel _ (by decide)]
  · apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,UScalarTy.U32_numBits_eq,both,UScalar.val_or,
      Nat.or_mod_two_pow,low,high_value,Nat.mod_eq_of_lt fit,Nat.mul_mod_left,Nat.or_zero]

theorem number (sym n lo id : Std.U32) (k : Bool) :
    Occ.impl.local (record sym n (both lo id) k) = ok id := by
  let hi : Std.U64 := ⟨(both lo id).bv >>> 32⟩
  have call : both lo id >>> 32#i32 = ok hi := rfl
  have eq : hi.val = id.val := by
    change ((both lo id).bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    exact (parts lo id).1
  have cast : UScalar.cast .U32 hi = id := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  simp only [Occ.impl.local,record,core.sync.atomic.AtomicU64Align8U64.impl.load,bind_ok,call,cast]

end LinkReference.Occurrence
