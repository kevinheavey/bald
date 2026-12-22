import PatchSplit
namespace LinkPatch.Workers
open Aeneas Aeneas.Std Result

private theorem plus (a b : Std.Usize) :
    (core.num.Usize.saturating_add a b).val = min Std.Usize.max (a.val + b.val) := by
  unfold core.num.Usize.saturating_add UScalar.saturating_add
  rw [UScalar.max_def]
  change (BitVec.ofNat UScalarTy.Usize.numBits
    (min (2^UScalarTy.Usize.numBits - 1) (a.val + b.val))).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by
    have := Nat.two_pow_pos UScalarTy.Usize.numBits
    omega)]
  simp [Std.Usize.max,Std.Usize.numBits]

private theorem minus (a b : Std.Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  unfold core.num.Usize.saturating_sub UScalar.saturating_sub
  change (BitVec.ofNat UScalarTy.Usize.numBits (max 0 (a.val - b.val))).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by
    have := a.bv.isLt
    change a.val < 2^UScalarTy.Usize.numBits at this
    omega),Nat.max_eq_right (Nat.zero_le _)]

theorem total (old size holes : Std.Usize) :
    ∃ n, PatchSplit.copy_total old size holes = ok n ∧
      n.val = min Std.Usize.max (old.val + (size.val - holes.val)) :=
  ⟨core.num.Usize.saturating_add old (core.num.Usize.saturating_sub size holes),
    by simp only [PatchSplit.copy_total,lift,bind_ok],
    by rw [plus,minus]⟩

theorem cutoff (count n : Std.Usize) :
    PatchSplit.enough_work count n = ok (decide (32 ≤ count.val ∧ 4194304 ≤ n.val)) := by
  have shift : (4#usize <<< 20#i32) = ok 4194304#usize := by
    change UScalar.shiftLeft (4#usize) 20 = _
    have width : 20 < UScalarTy.Usize.numBits := by
      change 20 < System.Platform.numBits
      rcases System.Platform.numBits_eq with e|e <;> omega
    rw [UScalar.shiftLeft,ite_eq_left width]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    change ((4#usize).bv <<< 20).toNat = (4194304#usize).val
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    change (4#usize).val * 2^20 % 2^System.Platform.numBits = (4194304#usize).val
    simp only [show (4#usize).val = 4 by simp,show (4194304#usize).val = 4194304 by simp]
    rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  by_cases enough : 32 ≤ count.val <;>
    simp [PatchSplit.enough_work,PatchSplit.MIN_PATCHES,shift,enough]

end LinkPatch.Workers
#print axioms LinkPatch.Workers.total
#print axioms LinkPatch.Workers.cutoff
