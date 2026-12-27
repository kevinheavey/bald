import KeyNumbers
import MarkMask

/-! Count the present, strictly earlier keys in a bitmap word.
Keys start at one. A key at the top of a word shifts by 63. -/
open Aeneas Aeneas.Std Result Wasm.Marks
open KeyNumbers.bald_resolve_names
namespace LinkReference.Keys

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

/- Relate the wrapping operators of the unchecked translation to the
successful checked operations. Recover their bit patterns
from the same bounds, including the shift count before the u32 cast. -/
theorem bothAdd {x y z : Std.U32} (h : x + y = ok z) :
    x + y = ok z ∧ Std.U32.wrapping_add x y = z := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact ⟨h,(UScalar.eq_equiv_bv_eq _ _).mpr e.2.2.symm⟩

theorem bothLiftAdd {x y z : Std.U32} (h : x + y = ok z) :
    x + y = ok z ∧ lift (Std.U32.wrapping_add x y) = ok z :=
  ⟨h,congrArg ok (bothAdd h).2⟩

theorem bothInc {x y z : Std.Usize} (h : x + y = ok z) :
    x + y = ok z ∧ lift (Std.Usize.wrapping_add x y) = ok z := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact ⟨h,congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr e.2.2.symm)⟩

theorem bothSub {x y z : Std.U32} (h : x - y = ok z) :
    x - y = ok z ∧ Std.U32.wrapping_sub x y = z := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  exact ⟨h,(UScalar.eq_equiv_bv_eq _ _).mpr e.2.2.symm⟩

theorem bothIndex {x y z : Std.Usize} (h : x - y = ok z) :
    x - y = ok z ∧ lift (Std.Usize.wrapping_sub x y) = ok z := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  exact ⟨h,congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr e.2.2.symm)⟩

theorem bothLow {x y z : Std.U64} (h : x - y = ok z) :
    x - y = ok z ∧ Std.U64.wrapping_sub x y = z := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  exact ⟨h,(UScalar.eq_equiv_bv_eq _ _).mpr e.2.2.symm⟩

theorem bothMul {x y z : Std.Usize} (h : x * y = ok z) :
    x * y = ok z ∧ lift (Std.Usize.wrapping_mul x y) = ok z := by
  have e := UScalar.mul_equiv x y
  change x.mul y = ok z at h
  rw [h] at e
  exact ⟨h,congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr e.2.2.symm)⟩

theorem bothShl {x z : Std.U64} {s : Std.Usize} (h : x <<< s = ok z) :
    x <<< s = ok z ∧ lift (Std.U64.wrapping_shl x (UScalar.cast .U32 s)) = ok z := by
  refine ⟨h,?_⟩
  change UScalar.shiftLeft x s.val = ok z at h
  unfold UScalar.shiftLeft at h
  split at h
  · rename_i lt
    change s.val < 64 at lt
    rw [Std.U64.wrapping_shl,UScalar.wrapping_shl,UScalar.cast_val_eq,
      Nat.mod_eq_of_lt (show s.val < 2^UScalarTy.U32.numBits by change s.val < 2^32; omega),
      Nat.mod_eq_of_lt (show s.val < UScalarTy.U64.numBits from lt)]
    exact h
  · simp at h

def word (k : Std.Usize) : Nat := (k.val - 1) / 64

def offset (k : Std.Usize) : Nat := (k.val - 1) % 64

def flag (n : Nat) : Std.U64 := ⟨single n⟩

def prior (bits : Std.U64) (n : Nat) : Nat := ((hot bits.bv).filter (· < n)).length

theorem offset_lt (k : Std.Usize) : offset k < 64 := Nat.mod_lt _ (by decide)

theorem position (k : Std.Usize) (nz : 0 < k.val) :
    ∃ w, key_position k = ok (w,flag (offset k)) ∧ w.val = word k := by
  obtain ⟨idx,sub,hi,_⟩ := returned (UScalar.sub_spec (x := k) (y := 1#usize) nz)
  obtain ⟨w,div,hw⟩ := UScalar.div_spec idx (y := 64#usize) (by decide)
  obtain ⟨s,rem,hs⟩ := returned (UScalar.rem_spec idx (y := 64#usize) (by decide))
  have off : s.val = offset k := by rw [hs,hi]; rfl
  have shift : 1#u64 <<< s = ok (flag (offset k)) := by
    change UScalar.shiftLeft 1#u64 s.val = _
    rw [off,UScalar.shiftLeft,ite_eq_left (show offset k < UScalarTy.U64.numBits from offset_lt k)]
    rfl
  exact ⟨w,by simp [key_position,KEY_WORD,bothIndex sub,div,rem,bothShl shift],by rw [hw,hi]; rfl⟩

theorem masked (bits low : Std.U64) (n : Nat) (value : low.val = 2^n - 1) :
    hot (bits &&& low).bv = (hot bits.bv).filter (· < n) := by
  apply (increasing _).eq_of_mem_iff ((increasing _).filter _)
  intro i
  have test : low.bv.getLsbD i = decide (i < n) := by
    change low.val.testBit i = _
    rw [value,Nat.testBit_two_pow_sub_one]
  change i ∈ hot (bits.bv &&& low.bv) ↔ _
  rw [mem,BitVec.getLsbD_and,test,List.mem_filter,mem]
  simp [and_assoc]

theorem one_bit {n : Nat} (small : n < 64) : (flag n).val = 2^n := by
  change (1#64 <<< n).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  simp
  exact (show 2^n < 2^64 from Nat.pow_lt_pow_right (by decide) small)

theorem counted (bits : Std.U64) : (core.num.U64.count_ones bits).val = (hot bits.bv).length := by
  have cap := capacity bits.bv
  change (bits.bv.cpop.setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth,ones]
  exact Nat.mod_eq_of_lt (by omega)

theorem ranked (first : Std.U32) (bits : Std.U64) {n : Nat} (small : n < 64)
    (bound : first.val + prior bits n < 2^32) :
    ∃ id, rank first bits (flag n) = ok id ∧ id.val = first.val + prior bits n := by
  obtain ⟨low,sub,val,_⟩ := returned (UScalar.sub_spec (x := flag n) (y := 1#u64)
    (by rw [one_bit small]; exact Nat.two_pow_pos n))
  have count : (core.num.U64.count_ones (bits &&& low)).val = prior bits n := by
    rw [counted,masked bits low n (by rw [val,one_bit small]; rfl)]
    rfl
  obtain ⟨id,add,h⟩ := returned (UScalar.add_spec (x := first) (y := core.num.U64.count_ones (bits &&& low))
    (by rw [count]; scalar_tac))
  exact ⟨id,by simp [rank,bothLow sub,lift,bothAdd add],by rw [h,count]⟩

end LinkReference.Keys
