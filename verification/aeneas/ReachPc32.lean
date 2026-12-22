import Straight
import OutputApplyUtil

/-! A four-byte PC-relative field is accepted exactly when some field
reaches the target, and then it reaches it. -/
open Aeneas Aeneas.Std Result bald_output_apply_util
namespace ReachPc32

/-- The address a signed four-byte field at `place` refers to. -/
def reached (place : BitVec 64) (field : BitVec 32) : BitVec 64 := place + field.signExtend 64

theorem pc32_value_complete (symbol addend place : Std.I64) :
    ∃ r, pc32_value symbol addend place = ok r ∧
      match r with
      | .Ok field => reached place.bv field.bv = symbol.bv + addend.bv
      | .Err _ => ∀ field, reached place.bv field ≠ symbol.bv + addend.bv := by
  have move : ∀ x : BitVec 64, place.bv + x = symbol.bv + addend.bv ↔ x = symbol.bv + addend.bv - place.bv := by
    intro x
    constructor <;> intro h
    · rw [← h]
      simp
    · rw [h,BitVec.add_comm,BitVec.sub_add_cancel]
  simp only [pc32_value,bald_arithmetic.signed_word32,lift,bind_ok,core.convert.num.TryFromI32I64.try_from,
    core.option.Option.map,core.option.Option.ok_or]
  generalize same : core.num.I64.wrapping_sub (core.num.I64.wrapping_add symbol addend) place = value
  have bits : value.bv = symbol.bv + addend.bv - place.bv := by rw [← same]; rfl
  split
  · rename_i fits
    refine ⟨.Ok (IScalar.hcast .U32 (I32.ofIntCore value.val fits)),?_,?_⟩
    · simp [core.result.Result.ok,
        bald_arithmetic.signed_word32.closure.Insts.CoreOpsFunctionFnOnceTupleI32U32.call_once]
    change place.bv + _ = _
    rw [move,← bits]
    apply BitVec.eq_of_toInt_eq
    change (BitVec.signExtend 64 (BitVec.signExtend 32 (I32.ofIntCore value.val fits).bv)).toInt = value.val
    rw [BitVec.toInt_signExtend_of_le (by omega),BitVec.toInt_signExtend_of_le (by exact Nat.le_refl 32)]
    exact I32.ofInt_val_eq fits
  · rename_i far
    refine ⟨.Err (),by simp only [bind_ok,core.result.Result.ok],fun field reach => far ?_⟩
    rw [reached,move,← bits] at reach
    have small := field.toInt_lt
    have large := field.le_toInt
    change -2^31 ≤ value.bv.toInt ∧ value.bv.toInt < 2^31
    rw [← reach,BitVec.toInt_signExtend_of_le (by omega)]
    omega

#print axioms pc32_value_complete

end ReachPc32
