import SimdMasks
import Callers

open Aeneas Aeneas.Std Result
open Aeneas.Std.FearlessSimd

namespace Wide

theorem aligned : ∀ i : Fin 64,
    ((0x5555#64).getLsbD i.val = true ↔ i.val < 16 ∧ i.val % 2 = 0) ∧
    ((0x1111#64).getLsbD i.val = true ↔ i.val < 16 ∧ i.val % 4 = 0) := by
  decide +kernel

/-- Every set bit is an aligned start of an entire zero code unit and
every such unit is marked. This covers all 64 bits, including the high
bits that must stay clear when enumerating the terminators. -/
theorem ends (a : Array Std.U8 16#usize) (w : Std.Usize)
    (hw : w = 2#usize ∨ w = 4#usize) :
    ∃ m, callers.wide_zeros_16 () a w = ok m ∧ ∀ i : Fin 64,
      m.bv.getLsbD i.val = true ↔ i.val + w.val ≤ 16 ∧ i.val % w.val = 0 ∧
        ∀ k : Nat, k < w.val → a.val[i.val + k]? = some 0#u8 := by
  let v : Bytes16 := fun j => (a.val[j.val]'(by simp)).bv
  have hv : bytes16 () a.to_slice = ok v := by
    unfold bytes16
    rw [dite_eq_left (by simp)]
    simp [v]
  let z := bits16 (eq16 v 0#u8)
  have bit (j : Nat) : z.bv.getLsbD j = true ↔ a.val[j]? = some 0#u8 := by
    by_cases hj : j < 16
    · unfold z bits16
      rw [Scan.lane _ _ (by omega), dite_eq_left hj, List.getElem?_eq_getElem (by simp; omega)]
      simp [eq16, v]
      constructor
      · intro h; exact UScalar.eq_of_val_eq (congrArg BitVec.toNat h)
      · intro h; simp [h]
    · rw [List.getElem?_eq_none (by simp; omega)]
      by_cases h : j < 64
      · unfold z bits16
        rw [Scan.lane _ _ h, dite_eq_right hj]
        simp
      · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
        simp
  have shr1 : z >>> 1#i32 = ok (⟨z.bv >>> 1⟩ : Std.U64) := by
    change UScalar.shiftRight_IScalar z 1#i32 = _
    rfl
  let pairs : Std.U64 := z &&& (⟨z.bv >>> 1⟩ : Std.U64)
  have shr2 : pairs >>> 2#i32 = ok (⟨pairs.bv >>> 2⟩ : Std.U64) := by
    change UScalar.shiftRight_IScalar pairs 2#i32 = _
    rfl
  simp only [callers.wide_zeros_16, lift, bind_ok, hv]
  rw [shr1, bind_ok]
  rw [shr2, bind_ok]
  rcases hw with rfl | rfl
  · refine ⟨_, rfl, ?_⟩
    intro i
    change ((z.bv &&& (z.bv >>> 1)) &&& 0x5555#64).getLsbD i.val = true ↔ _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Bool.and_eq_true, (aligned i).1, bit]
    simp
    constructor
    · rintro ⟨ha,hb,hi,hm⟩
      refine ⟨by omega,hm,?_⟩
      intro k hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact ha
      · rwa [Nat.add_comm]
    · rintro ⟨hi,hm,hzero⟩
      exact ⟨by simpa using hzero 0 (by decide), by simpa [Nat.add_comm] using hzero 1 (by decide), by omega, hm⟩
  · refine ⟨_, rfl, ?_⟩
    intro i
    let p := z.bv &&& (z.bv >>> 1)
    change ((p &&& (p >>> 2)) &&& 0x1111#64).getLsbD i.val = true ↔ _
    simp only [p, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Bool.and_eq_true, (aligned i).2, bit]
    simp
    constructor
    · rintro ⟨ha,hb,hc,hd,hi,hm⟩
      refine ⟨by omega,hm,?_⟩
      intro k hk
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      · exact ha
      · rwa [Nat.add_comm]
      · rwa [Nat.add_comm]
      · rw [show i.val + 3 = 1 + (2 + i.val) by omega]; exact hd
    · rintro ⟨hi,hm,hzero⟩
      refine ⟨?_,?_,?_,?_,by omega,hm⟩
      · simpa using hzero 0 (by decide)
      · simpa [Nat.add_comm] using hzero 1 (by decide)
      · simpa [Nat.add_comm] using hzero 2 (by decide)
      · rw [show 1 + (2 + i.val) = i.val + 3 by omega]; exact hzero 3 (by decide)

#print axioms ends
end Wide
