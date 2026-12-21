import MarkMask
import MarkGeometry
import OverflowMode

/-! Word arithmetic in both Rust overflow modes. Every shift count
used by the bitmap code is strictly below the width. -/
open Aeneas Aeneas.Std Result
namespace Wasm.Marks

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem divide (c : Std.Usize) :
    ∃ q r : Std.Usize, c / 64#usize = ok q ∧ c % 64#usize = ok r ∧
      q.val = c.val/64 ∧ r.val = c.val%64 := by
  obtain ⟨q,div,hq⟩ := returned (Std.Usize.div_spec c (y := 64#usize) (by decide))
  obtain ⟨r,rem,hr⟩ := returned (Std.Usize.rem_spec c (y := 64#usize) (by decide))
  exact ⟨q,r,div,rem,hq,hr⟩

theorem round (n : Std.Usize) :
    ∃ m, core.num.Usize.div_ceil n 64#usize = ok m ∧ m.val = span n.val := by
  obtain ⟨m,run,lo,hi⟩ := returned (UScalar.div_ceil.spec_bounds n 64#usize (by decide))
  refine ⟨m,run,?_⟩
  simp at lo hi
  unfold span
  omega

theorem smaller (n : Std.Usize) :
    (core.cmp.impls.OrdUsize.min n 64#usize).val = min n.val 64 := by
  unfold core.cmp.impls.OrdUsize.min
  split <;> rename_i h <;> simp at h ⊢ <;> omega

theorem amount (s : Std.Usize) (lt : s.val < 64) :
    (UScalar.cast .U32 s).val % UScalarTy.U64.numBits = s.val := by
  rw [UScalarTy.U64_numBits_eq,UScalar.cast_val_eq,
    Nat.mod_eq_of_lt (show s.val < 2^UScalarTy.U32.numBits by simp; omega),Nat.mod_eq_of_lt lt]

def asWord (w : Word) : Std.U64 := ⟨w⟩

theorem left (s : Std.Usize) (lt : s.val < 64) :
    1#u64 <<< s = ok (asWord (single s.val)) ∧
    Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 s) = asWord (single s.val) := by
  constructor
  · change UScalar.shiftLeft 1#u64 s.val = _
    rw [UScalar.shiftLeft,ite_eq_left (show s.val < UScalarTy.U64.numBits from lt)]
    rfl
  · apply (UScalar.eq_equiv_bv_eq _ _).mpr
    rw [Std.U64.wrapping_shl,UScalar.wrapping_shl_bv_eq,amount s lt]
    rfl

theorem right (s : Std.Usize) (lt : s.val < 64) :
    core.num.U64.MAX >>> s = ok (asWord (mask (64-s.val))) ∧
    Std.U64.wrapping_shr core.num.U64.MAX (UScalar.cast .U32 s) =
      asWord (mask (64-s.val)) := by
  unfold mask
  rw [show 64-(64-s.val) = s.val by omega]
  constructor
  · change UScalar.shiftRight core.num.U64.MAX s.val = _
    rw [UScalar.shiftRight,ite_eq_left (show s.val < UScalarTy.U64.numBits from lt)]
    rfl
  · apply (UScalar.eq_equiv_bv_eq _ _).mpr
    rw [Std.U64.wrapping_shr,UScalar.wrapping_shr_bv_eq,amount s lt]
    rfl

theorem checkBit (w : Std.U64) (i : Nat) (small : i < 64) :
    (w &&& asWord (single i) != 0#u64) = w.bv.getLsbD i := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,ne_eq,UScalar.eq_equiv_bv_eq]
  exact fires _ _ small

#print axioms returned
#print axioms divide
#print axioms round
#print axioms smaller
#print axioms amount
#print axioms left
#print axioms right
#print axioms checkBit
end Wasm.Marks
