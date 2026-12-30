import MarkHot
import Straight

/-! How many of the lowest bits of a word are set. Tables that have a bit for each row find a row's place this way. -/
open Aeneas Aeneas.Std Result
namespace LowCount

/-- **The low bits of a word are counted.** -/
theorem count_low (w low : Std.U64) (m : Nat) (lt : m < 64) (is : low.val = 2^m-1) :
    (core.num.U64.count_ones (w &&& low)).val = ((List.range m).filter fun j => w.val.testBit j).length := by
  change ((w.bv &&& low.bv).cpop.setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (BitVec.toNat_cpop_le _) (by decide)),Wasm.Marks.ones,Wasm.Marks.hot]
  have whole : List.range 64 = List.range m ++ (List.range (64-m)).map (m+·) := by rw [← List.range_add]; congr 1; omega
  have bit (j : Nat) : (w.bv &&& low.bv).getLsbD j = (w.val.testBit j && decide (j < m)) := by
    rw [BitVec.getLsbD_and]
    congr 1
    change low.val.testBit j = _
    rw [is,Nat.testBit_two_pow_sub_one]
  rw [whole,List.filter_append,List.length_append]
  have none_ : ((List.range (64-m)).map (m+·)).filter (w.bv &&& low.bv).getLsbD = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    rw [bit]; simp
  rw [none_,List.length_nil,Nat.add_zero]
  congr 1
  apply List.filter_congr
  intro j hj
  rw [bit]; simp [List.mem_range.mp hj]

/-- The word with only bit `m`. -/
theorem shl_one (m : Std.Usize) (lt : m.val < 64) : ∃ b : Std.U64, (1#u64 : Std.U64) <<< m = ok b ∧
    Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 m) = b ∧ b.val = 2^m.val := by
  refine ⟨⟨(1#u64 : Std.U64).bv <<< m.val⟩,?_,?_,?_⟩
  · change UScalar.shiftLeft (1#u64 : Std.U64) m.val = _
    simp only [UScalar.shiftLeft,show m.val < UScalarTy.U64.numBits from lt,ite_true]
    rfl
  · have cast : (UScalar.cast .U32 m : Std.U32).val = m.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_trans lt (by decide))
    have := Straight.shlU64By 1#u64 (UScalar.cast .U32 m) (by rw [cast]; exact lt)
    rw [cast] at this; exact this
  · change ((1#64 : BitVec 64) <<< m.val).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    simp
    exact Nat.pow_lt_pow_right (by decide) lt

theorem has_bit (w b : Std.U64) (m : Nat) (is : b.val = 2^m) : (w &&& b != 0#u64) = w.val.testBit m := by
  have v : (w &&& b).val = 2^m * (w.val.testBit m).toNat := by rw [UScalar.val_and,is,Nat.and_two_pow,Nat.mul_comm]
  rw [Bool.eq_iff_iff,bne_iff_ne]
  constructor
  · intro no
    by_contra z
    apply no
    apply UScalar.eq_of_val_eq
    rw [v]
    simp [Bool.eq_false_iff.mpr z]
  · intro t e
    have := congrArg UScalar.val e
    rw [v,t] at this
    simp at this

/-- A number of 32 bits fits in a `usize`. -/
theorem wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))

#print axioms count_low
end LowCount
