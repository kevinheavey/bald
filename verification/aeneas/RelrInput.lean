import RelrOctets

/-! Byte-level specifications for the program header and symbol readers.
RelrReads proves that the extracted readers implement these specifications. -/
open Aeneas Aeneas.Std Result
namespace Relr.Extracted.Reader

def field (s : Slice Std.U8) (pos width : Nat) : Nat :=
  value (((s.val.drop pos).take width).map UScalar.val)

def scalar {ty : UScalarTy} (n : Nat) : UScalar ty := ⟨BitVec.ofNat _ n⟩

theorem asScalar {ty : UScalarTy} (x : UScalar ty) : scalar x.val = x := by
  unfold scalar
  rw [UScalar.val, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem timesSize (x y : Std.Usize) (fits : x.val * y.val ≤ Std.Usize.max) :
    (x * y : Result Std.Usize) = ok (x.wrapping_mul y) ∧ (x.wrapping_mul y).val = x.val * y.val := by
  have val : (x.wrapping_mul y).val = x.val * y.val := by
    rw [Std.Usize.wrapping_mul_val_eq, Nat.mod_eq_of_lt]
    rw [UScalar.size_def]
    rw [Std.Usize.max_def, Std.Usize.numBits_def] at fits
    have : 0 < 2 ^ UScalarTy.Usize.numBits := by positivity
    omega
  have spec := UScalar.mul_spec (x := x) (y := y) (by rw [UScalar.max_USize_eq]; exact fits)
  refine ⟨?_, val⟩
  cases e : (x * y : Result Std.Usize) <;> rw [e] at spec <;> simp at spec
  exact congrArg ok (UScalar.val_eq_imp _ _ (by omega))

theorem plusSize (x y : Std.Usize) (h : x.val + y.val ≤ Std.Usize.max) :
    (x + y : Result Std.Usize) = ok (Std.Usize.wrapping_add x y) ∧
    (Std.Usize.wrapping_add x y).val = x.val + y.val := by
  have v : (Std.Usize.wrapping_add x y).val = x.val + y.val := by
    rw [Std.Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt]
    rw [UScalar.size_def]
    rw [Std.Usize.max_def, Std.Usize.numBits_def] at h
    have pos : 0 < 2 ^ UScalarTy.Usize.numBits := by positivity
    omega
  refine ⟨?_, v⟩
  have spec := UScalar.add_spec (x := x) (y := y) (by rw [UScalar.max_USize_eq]; exact h)
  cases e : (x + y : Result Std.Usize) <;> rw [e] at spec <;> simp at spec
  exact congrArg ok (UScalar.val_eq_imp _ _ (spec.trans v.symm))

private theorem valueBound (xs : List Std.U8) :
    value (xs.map UScalar.val) < 256 ^ xs.length := by
  induction xs with
  | nil => simp [value]
  | cons a xs ih =>
    have ha : a.val < 256 := UScalar.hmax a
    rw [List.map_cons, value, List.length_cons, Nat.pow_succ]
    omega

theorem fieldBound (s : Slice Std.U8) (p n : Nat) : field s p n < 256^n := by
  have h := valueBound ((s.val.drop p).take n)
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

def window (s : Slice Std.U8) (start size : Nat) : Option (Slice Std.U8) :=
  if h : start + size ≤ s.val.length then
    some (.from ((s.val.drop start).take size) (by
      have := s.property
      simp only [List.length_take, List.length_drop]
      omega))
  else none

private theorem concatValue (xs ys : List Nat) :
    value (xs ++ ys) = value xs + 256^xs.length * value ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.cons_append, value, ih, List.length_cons, pow_succ]
    ring

theorem split64 (s : Slice Std.U8) (p : Nat) (fits : p + 8 ≤ s.val.length) :
    field s p 8 = field s p 4 + 2^32 * field s (p+4) 4 := by
  have len : ((s.val.drop p).take 4).length = 4 := by simp; omega
  unfold field
  rw [show 8 = 4+4 by rfl, List.take_add, List.map_append, concatValue, List.length_map, len,
    List.drop_drop]
  rfl

theorem narrow32 (x : Std.U64) (h : x.val < 2^32) :
    core.convert.num.TryFromU32U64.try_from x =
      ok (.Ok (scalar x.val)) := by
  unfold core.convert.num.TryFromU32U64.try_from core.num.tryFromUScalar
  split
  · rfl
  · scalar_tac

end Relr.Extracted.Reader
