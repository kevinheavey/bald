import SimdMasks
import Callers

open Aeneas Aeneas.Std Result ControlFlow Error
open Aeneas.Std.FearlessSimd callers

namespace Simd

theorem room (s : Slice Std.U8) (hs : s.val.length ≤ Isize.max.toNat) :
    s.val.length + 32 ≤ Usize.max := by
  simp [Isize.max, Isize.numBits] at hs
  simp [Usize.max, Usize.numBits]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] at hs ⊢ <;> omega

theorem leByte {n : Nat} (xs : List (BitVec 8)) (h : 8 * xs.length = n)
    (i : Nat) (hi : i < xs.length) :
    ((BitVec.fromLEBytes xs).cast h).extractLsb' (8*i) 8 = xs[i] := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem (by omega),
    BitVec.getElem_cast, BitVec.fromLEBytes_getElem]
  simp [show (8*i+j)/8 = i by omega, show (8*i+j)%8 = j by omega]
  rfl

theorem divide (a b : Std.Usize) (h : 0 < b.val) :
    ∃ c, a / b = ok c ∧ c.val = a.val / b.val := by
  change ∃ c, UScalar.div _ _ = ok c ∧ _
  have hn : b.bv ≠ 0 := by intro he; simp [UScalar.val, he] at h
  simp only [UScalar.div, bne_iff_ne, ite_eq_left hn]
  exact ⟨_, rfl, BitVec.toNat_udiv⟩

theorem minus (i j : Std.Usize) (h : j.val ≤ i.val) :
    ∃ k, i - j = ok k ∧ k.val = i.val - j.val := by
  change ∃ k, UScalar.sub i j = ok k ∧ _
  rw [UScalar.sub, ite_eq_right (Nat.not_lt.mpr h)]
  refine ⟨_, rfl, ?_⟩
  exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.bv.isLt))

theorem position (test : core.ops.function.FnMut Unit Std.U8 Bool) (p : Std.U8 → Bool)
    (check : ∀ x, test.call_mut () x = ok (p x, ())) (s : Slice Std.U8) :
    ∃ o it, core.slice.iter.IteratorSliceIter.position test ⟨s, 0⟩ () = ok (o, it) ∧
    ∀ d : Std.Usize, d.val = s.val.length →
      (core.option.Option.unwrap_or o d).val = s.val.findIdx p := by
  rw [core.slice.iter.IteratorSliceIter.position_eq _ _ _ check]
  split
  · simp [core.option.Option.unwrap_or]
  · have bound : s.val.findIdx p ≤ s.val.length := List.findIdx_le_length
    simp [core.option.Option.unwrap_or]
    omega

theorem suffix (p : Std.U8 → Bool) (xs : List Std.U8) (i : Nat) (hi : i ≤ xs.findIdx p) :
    i + (xs.drop i).findIdx p = xs.findIdx p := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : i < xs.findIdx p := hi
    have hl := Nat.lt_of_lt_of_le h List.findIdx_le_length
    specialize ih (by omega)
    rw [List.drop_eq_getElem_cons hl] at ih
    simp only [List.findIdx_cons, List.not_of_lt_findIdx h, Bool.false_eq_true, ite_false] at ih
    omega

end Simd
