import LeFields
import Straight

/-! Signed words in little-endian bytes, and those that hold the distance from one address to another. -/
open Aeneas Aeneas.Std Result
namespace RelativeWord
set_option maxRecDepth 4000

/-- The number in little-endian bytes. -/
def number (signed : Bool) (l : List Std.U8) : Int :=
  if signed then Int.bmod (Stub.unsigned l) (2 ^ (8 * l.length)) else Stub.unsigned l

/-- The numbers that `n` bytes hold. -/
def Fits (n : Nat) (signed : Bool) (v : Int) : Prop :=
  if signed then -2 ^ (8 * n - 1) ≤ v ∧ v < 2 ^ (8 * n - 1) else 0 ≤ v ∧ v < 2 ^ (8 * n)

/-- Signed bytes of a word have its signed value. -/
theorem signed_bytes {w n : Nat} (whole : w = 8 * n) (b : BitVec w) (l : List Std.U8) (is : l = b.toLEBytes.map (@UScalar.mk .U8)) :
    l.length = n ∧ number true l = b.toInt := by
  subst whole is
  have len : (b.toLEBytes.map (@UScalar.mk .U8)).length = n := by simp; omega
  refine ⟨len,?_⟩
  rw [number,ite_eq_left rfl,len,LeFields.value (Nat.mul_mod_right ..),BitVec.toInt_eq_toNat_bmod]

theorem toI32 (v : Std.I64) :
    (∃ x, core.convert.num.TryFromI32I64.try_from v = ok (.Ok x) ∧ Fits 4 true v.val ∧
      (core.num.I32.to_le_bytes x).val.length = 4 ∧ number true (core.num.I32.to_le_bytes x).val = v.val) ∨
    (core.convert.num.TryFromI32I64.try_from v = ok (.Err ()) ∧ ¬Fits 4 true v.val) := by
  by_cases h : -2^31 ≤ v.val ∧ v.val < 2^31
  · obtain ⟨len,is⟩ := signed_bytes (n := 4) rfl (Std.I32.ofIntCore v.val h).bv (core.num.I32.to_le_bytes (.ofIntCore v.val h)).val
      (by simp [core.num.I32.to_le_bytes])
    exact .inl ⟨_,dite_eq_left h,h,len,is.trans (Std.I32.ofInt_val_eq h)⟩
  · exact .inr ⟨dite_eq_right h,h⟩

theorem unsigned_lt (l : List Std.U8) : Stub.unsigned l < 2 ^ (8 * l.length) := by
  rw [← Stub.little]
  have := (BitVec.fromLEBytes (l.map Std.U8.bv)).isLt
  simpa using this

theorem unsigned_one (a b : List Std.U8) (len : a.length = b.length) (h : Stub.unsigned a = Stub.unsigned b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at len
    | cons y b =>
      simp only [Stub.unsigned] at h
      have hx : x.val < 256 := x.bv.isLt
      have hy : y.val < 256 := y.bv.isLt
      rw [UScalar.eq_of_val_eq (show x.val = y.val by omega),ih b (by simpa using len) (by omega)]

theorem number_one {signed : Bool} {a b : List Std.U8} (len : a.length = b.length) (h : number signed a = number signed b) : a = b := by
  refine unsigned_one a b len ?_
  have ha := unsigned_lt a
  have hb := unsigned_lt b
  rw [← len] at hb
  unfold number at h
  rw [← len] at h
  generalize 2 ^ (8 * a.length) = m at *
  split at h
  · rw [Int.bmod_def,Int.bmod_def,Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at h
    split at h <;> split at h <;> omega
  · omega

/-- Four bytes that lead from `base` to `target`, by a signed displacement and addresses of 64 bits. -/
def Points (base target : Nat) (b : List Std.U8) : Prop :=
  b.length = 4 ∧ ((base : Int) + number true b - target) % 2^64 = 0

theorem four_fits {b : List Std.U8} (len : b.length = 4) : Fits 4 true (number true b) := by
  have := unsigned_lt b
  rw [len] at this
  simp only [Fits,number,ite_true,len]
  rw [Int.bmod_def]
  split <;> omega

/-- The displacement of one pointer, if any four bytes can hold it. -/
theorem pointer (base target : Std.U64) :
    (∃ x, core.convert.num.TryFromI32I64.try_from (UScalar.hcast .I64 (core.num.U64.wrapping_sub target base)) = ok (.Ok x) ∧
      Points base.val target.val (core.num.I32.to_le_bytes x).val) ∨
    (core.convert.num.TryFromI32I64.try_from (UScalar.hcast .I64 (core.num.U64.wrapping_sub target base)) = ok (.Err ()) ∧
      ∀ b, ¬Points base.val target.val b) := by
  have gap : (UScalar.hcast .I64 (core.num.U64.wrapping_sub target base) : Std.I64).val =
      Int.bmod ((target.val : Int) - base.val) (2^64) := by
    change ((target.bv - base.bv).setWidth 64).toInt = _
    rw [BitVec.setWidth_eq,BitVec.toInt_eq_toNat_bmod,BitVec.toNat_sub]
    have a : target.bv.toNat = target.val := rfl
    have b : base.bv.toNat = base.val := rfl
    have := target.bv.isLt; have := base.bv.isLt
    rw [a,b,Int.bmod_def,Int.bmod_def]
    split <;> split <;> omega
  rw [Int.bmod_def] at gap
  rcases toI32 (UScalar.hcast .I64 (core.num.U64.wrapping_sub target base)) with ⟨x,run,_,len,is⟩ | ⟨run,no⟩
  · refine .inl ⟨x,run,len,?_⟩
    rw [is,gap]; split <;> omega
  · refine .inr ⟨run,fun b ⟨len,h⟩ => no ?_⟩
    have fits := four_fits len
    simp only [Fits,ite_true] at fits ⊢
    split at gap <;> omega

theorem slice_of {n : Std.Usize} (a : Array Std.U8 n) : (Array.to_slice a).val = a.val := by simp [Array.to_slice]

theorem counted (n : Std.Usize) :
    (∃ y, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Ok y) ∧ y.val = n.val ∧ n.val < 2^32) ∨
    (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Err ()) ∧ 2^32 ≤ n.val) := by
  obtain ⟨r,run,small,big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n)
  by_cases h : n.val ≤ Std.U32.max
  · obtain ⟨y,rfl,eq⟩ := small h
    exact .inl ⟨y,run,eq,by scalar_tac⟩
  · obtain rfl := big (by omega)
    exact .inr ⟨run,by scalar_tac⟩

theorem grow (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (room : v.val.length + s.val.length ≤ Std.Usize.max) :
    ∃ w, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w ∧ w.val = v.val ++ s.val :=
  Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (by intros; rfl) room)

end RelativeWord
