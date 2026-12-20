import Aeneas

/-! Aeneas emits checked arithmetic with overflow checking enabled
and wrapping operations otherwise. Use the same mathematical result
in both proofs after establishing that the checked operation succeeds. -/
open Aeneas Aeneas.Std Result
namespace OverflowMode

private theorem add {t} {x y z : UScalar t} (run : x + y = ok z) :
    UScalar.wrapping_add x y = z := by
  have spec := UScalar.add_equiv x y
  rw [run] at spec
  exact (UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm

private theorem sub {t} {x y z : UScalar t} (run : x - y = ok z) :
    UScalar.wrapping_sub x y = z := by
  have spec := UScalar.sub_equiv x y
  rw [run] at spec
  exact (UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm

theorem addSize {x y z : Std.Usize} (run : x + y = ok z) :
    x + y = ok z ∧ Std.Usize.wrapping_add x y = z :=
  ⟨run,add run⟩

theorem add64 {x y z : Std.U64} (run : x + y = ok z) :
    x + y = ok z ∧ Std.U64.wrapping_add x y = z :=
  ⟨run,add run⟩

theorem subSize {x y z : Std.Usize} (run : x - y = ok z) :
    x - y = ok z ∧ Std.Usize.wrapping_sub x y = z :=
  ⟨run,sub run⟩

theorem sub64 {x y z : Std.U64} (run : x - y = ok z) :
    x - y = ok z ∧ Std.U64.wrapping_sub x y = z :=
  ⟨run,sub run⟩

theorem mulSize {x y z : Std.Usize} (run : x * y = ok z) :
    x * y = ok z ∧ Std.Usize.wrapping_mul x y = z := by
  have spec := UScalar.mul_equiv x y
  change UScalar.mul x y = ok z at run
  rw [run] at spec
  exact ⟨run,(UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm⟩

theorem addShift {x y z : Std.I32} (run : x + y = ok z) :
    x + y = ok z ∧ Std.I32.wrapping_add x y = z := by
  have spec := IScalar.add_equiv x y
  rw [run] at spec
  exact ⟨run,(IScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm⟩

theorem left64 {x z : Std.U64} {s : Std.I32} (run : x <<< s = ok z) :
    x <<< s = ok z ∧ Std.U64.wrapping_shl x (IScalar.hcast .U32 s) = z := by
  refine ⟨run,?_⟩
  change UScalar.shiftLeft_IScalar x s = _ at run
  unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft at run
  split at run
  case isFalse => simp at run
  rename_i low
  split at run
  case isFalse => simp at run
  rename_i high
  simp only [UScalarTy.U64_numBits_eq,IScalar.toNat] at high
  have count : (IScalar.hcast .U32 s).val % UScalarTy.U64.numBits = s.toNat := by
    rw [UScalarTy.U64_numBits_eq,IScalar.hcast_val_eq,Int.emod_eq_of_lt low (by simp; omega),
      Nat.mod_eq_of_lt high]
  simp only [ok.injEq] at run
  rw [← run]
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  rw [Std.U64.wrapping_shl,UScalar.wrapping_shl_bv_eq,count]

theorem right32 {x z : Std.U32} {s : Std.Usize} (run : x >>> s = ok z) :
    x >>> s = ok z ∧ Std.U32.wrapping_shr x (UScalar.cast .U32 s) = z := by
  refine ⟨run,?_⟩
  change UScalar.shiftRight x s.val = _ at run
  unfold UScalar.shiftRight at run
  split at run
  case isFalse => simp at run
  rename_i high
  simp only [UScalarTy.U32_numBits_eq] at high
  have count : (UScalar.cast .U32 s).val % UScalarTy.U32.numBits = s.val := by
    rw [UScalarTy.U32_numBits_eq,UScalar.cast_val_eq,Nat.mod_eq_of_lt (show s.val < 2^UScalarTy.U32.numBits by simp; omega),Nat.mod_eq_of_lt high]
  simp only [ok.injEq] at run
  rw [← run]
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  rw [Std.U32.wrapping_shr,UScalar.wrapping_shr_bv_eq,count]

theorem liftAddSize {x y z : Std.Usize} (run : x + y = ok z) :
    x + y = ok z ∧ lift (Std.Usize.wrapping_add x y) = ok z :=
  ⟨run,congrArg ok (addSize run).2⟩

theorem liftMulSize {x y z : Std.Usize} (run : x * y = ok z) :
    x * y = ok z ∧ lift (Std.Usize.wrapping_mul x y) = ok z :=
  ⟨run,congrArg ok (mulSize run).2⟩

theorem leftSize {x z : Std.Usize} {s : Std.I32} (run : x <<< s = ok z) :
    x <<< s = ok z ∧ Std.Usize.wrapping_shl x (IScalar.hcast .U32 s) = z := by
  refine ⟨run,?_⟩
  change UScalar.shiftLeft_IScalar x s = _ at run
  unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft at run
  split at run
  case isFalse => simp at run
  rename_i low
  split at run
  case isFalse => simp at run
  rename_i high
  have count : (IScalar.hcast .U32 s).val % UScalarTy.Usize.numBits = s.toNat := by
    have hi : s.val < 2 ^ UScalarTy.U32.numBits := by scalar_tac
    rw [IScalar.hcast_val_eq,Int.emod_eq_of_lt low hi]
    exact Nat.mod_eq_of_lt high
  simp only [ok.injEq] at run
  rw [← run]
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  rw [Std.Usize.wrapping_shl,UScalar.wrapping_shl_bv_eq,count]

end OverflowMode
