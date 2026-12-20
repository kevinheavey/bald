import BucketDimensions
import BucketAccess

/-! The four header words describe a single bucket, one eight-byte
filter, and a six-bit shift. All Rust sizes are checked. -/
open Aeneas Aeneas.Std Result buckets
namespace Evidence.Bucket

theorem pairCount : core.num.Usize.saturating_sub 3#usize 1#usize = 2#usize := by
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat System.Platform.numBits (max 0 ((3#usize).val - (1#usize).val))).toNat = _
  simp only [BitVec.toNat_ofNat]
  rcases System.Platform.numBits_eq with e|e <;> simp [e]

theorem singlePower : core.num.Usize.is_power_of_two 1#usize = ok true := by
  obtain ⟨v,h,e⟩ := returned (core.num.Usize.is_power_of_two.spec 1#usize)
  rw [h]
  apply congrArg ok
  simpa using e

private theorem addition (x y z : Std.Usize) (eq : x.val + y.val = z.val) :
    Std.Usize.checked_add x y = some z := by
  have h := Std.Usize.checked_add_bv_spec x y
  cases e : Std.Usize.checked_add x y with
  | none => rw [e] at h; scalar_tac
  | some w =>
    rw [e] at h
    exact congrArg some (UScalar.eq_of_val_eq (h.2.1.trans eq))

theorem twice : Std.Usize.checked_mul 1#usize 2#usize = some 2#usize := by
  have h := Std.Usize.checked_mul_bv_spec 1#usize 2#usize
  cases e : Std.Usize.checked_mul 1#usize 2#usize with
  | none => rw [e] at h; scalar_tac
  | some w =>
    rw [e] at h
    exact congrArg some (UScalar.eq_of_val_eq (by simpa using h.2.1))

theorem plusHead :
    core.option.Option.and_then
      (check_gnu.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize lookup)
      (some 2#usize) 1#usize = ok (some 3#usize) := by
  simp only [core.option.Option.and_then,
    check_gnu.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    addition 2#usize 1#usize 3#usize (by simp)]

theorem plusLinks :
    core.option.Option.and_then
      (check_gnu.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize lookup)
      (some 3#usize) 2#usize = ok (some 5#usize) := by
  simp only [core.option.Option.and_then,
    check_gnu.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    addition 3#usize 2#usize 5#usize (by simp)]

theorem timesOne (x : Std.Usize) : 1#usize * x = ok x := by
  obtain ⟨z,e,v⟩ := returned (UScalar.mul_spec (x := 1#usize) (y := x) (by scalar_tac))
  rw [e]
  exact congrArg ok (UScalar.eq_of_val_eq (by simpa using v))

end Evidence.Bucket
