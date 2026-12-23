import Straight

/-! Exact sums and ranges of Rust's signed numbers. -/
open Aeneas Aeneas.Std Result
namespace WideInts

theorem window (a b v : Std.I128) : core.ops.range.Range.contains core.cmp.PartialOrdI128 core.cmp.PartialOrdI128
    core.cmp.PartialOrdI128 {start := a, «end» := b} v = ok (decide (a.val ≤ v.val ∧ v.val < b.val)) := by
  by_cases h : a.val ≤ v.val <;>
    simp [core.ops.range.Range.contains,core.cmp.impls.PartialOrdI128.le,core.cmp.impls.PartialOrdI128.lt,h]

theorem window64 (a b v : Std.I64) : core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
    core.cmp.PartialOrdI64 {start := a, «end» := b} v = ok (decide (a.val ≤ v.val ∧ v.val < b.val)) := by
  by_cases h : a.val ≤ v.val <;>
    simp [core.ops.range.Range.contains,core.cmp.impls.PartialOrdI64.le,core.cmp.impls.PartialOrdI64.lt,h]

/-! Sums of 128 bits, which hold every sum of a few 64-bit numbers -/

private theorem fits128 {a : Int} (h : -2 ^ 100 ≤ a ∧ a < 2 ^ 100) :
    IScalar.min .I128 ≤ a ∧ a ≤ IScalar.max .I128 := by
  rw [IScalar.min,IScalar.max]
  change -(2 : Int) ^ 127 ≤ a ∧ a ≤ (2 : Int) ^ 127 - 1
  omega

theorem plus {a b : Int} (x y : Std.I128) (hx : x.val = a) (hy : y.val = b) (h : -2 ^ 100 ≤ a + b ∧ a + b < 2 ^ 100) :
    ∃ z, x + y = ok z ∧ Std.I128.wrapping_add x y = z ∧ z.val = a + b := by
  subst hx hy
  have run := Straight.addI x y (fits128 h).1 (fits128 h).2
  have := IScalar.add_equiv x y
  rw [run] at this
  exact ⟨_,run,rfl,this.2.1⟩

theorem minus {a b : Int} (x y : Std.I128) (hx : x.val = a) (hy : y.val = b) (h : -2 ^ 100 ≤ a - b ∧ a - b < 2 ^ 100) :
    ∃ z, x - y = ok z ∧ Std.I128.wrapping_sub x y = z ∧ z.val = a - b := by
  subst hx hy
  exact Straight.minusI128 x y (by omega) (by omega)

theorem plus64 {a b : Int} (x y : Std.I64) (hx : x.val = a) (hy : y.val = b) (h : -2 ^ 63 ≤ a + b ∧ a + b < 2 ^ 63) :
    ∃ z, x + y = ok z ∧ Std.I64.wrapping_add x y = z ∧ z.val = a + b := by
  subst hx hy
  exact Straight.plusI64 x y (by omega) (by omega)

theorem minus64 {a b : Int} (x y : Std.I64) (hx : x.val = a) (hy : y.val = b) (h : -2 ^ 63 ≤ a - b ∧ a - b < 2 ^ 63) :
    ∃ z, x - y = ok z ∧ Std.I64.wrapping_sub x y = z ∧ z.val = a - b := by
  subst hx hy
  have lo : IScalar.min .I64 ≤ x.val - y.val := by rw [IScalar.min]; exact h.1
  have hi : x.val - y.val ≤ IScalar.max .I64 := by rw [IScalar.max]; change _ ≤ (2 : Int) ^ 63 - 1; omega
  obtain ⟨z,run,v⟩ := Straight.result (IScalar.sub_spec lo hi)
  have := IScalar.sub_equiv x y
  rw [run] at this ⊢
  exact ⟨z,rfl,((IScalar.eq_equiv_bv_eq _ _).mpr this.2.2).symm,v⟩

theorem negate {t} (x : IScalar t) (h : 0 < x.val) :
    ∃ y, -. x = ok y ∧ IScalar.wrapping_neg x = y ∧ y.val = -x.val := by
  have ne : x.val ≠ IScalar.min t := by
    have : (0 : Int) < 2 ^ (t.numBits - 1) := by positivity
    rw [IScalar.min]; omega
  obtain ⟨y,run,is⟩ := Straight.result (IScalar.neg_step x ne)
  refine ⟨y,run,(IScalar.eq_equiv_bv_eq _ _).mpr (BitVec.eq_of_toInt_eq ?_),is⟩
  have e : y.bv.toInt = -x.bv.toInt := is
  have := y.bv.toInt_eq_toNat_bmod
  change (-x.bv).toInt = y.bv.toInt
  rw [BitVec.toInt_neg,← e,BitVec.toInt_bmod_cancel]

theorem nat64 (x : Std.U64) : (core.convert.num.FromI128U64.from x).val = x.val ∧ 0 ≤ (x.val : Int) ∧ (x.val : Int) < 2 ^ 64 :=
  ⟨by simp,by omega,by have : x.bv.toNat < 2 ^ 64 := x.bv.isLt; change (x.bv.toNat : Int) < _; omega⟩

end WideInts
