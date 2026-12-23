import Straight

/-! The mask tests for `adrp xN` followed by `ldr xN, [xN]` or `add xN, xN`, as statements about the fields of the two words. -/
open Aeneas Aeneas.Std Result
namespace AdrWords

/-- `adrp xr, _`. -/
def Adrp (w r : Nat) : Prop := w / 2 ^ 31 = 1 ∧ w / 2 ^ 24 % 32 = 16 ∧ w % 32 = r
/-- `ldr xr, [xr, _]` of 64 bits. -/
def Load (w r : Nat) : Prop := w / 2 ^ 22 = 0x3e5 ∧ w / 2 ^ 5 % 32 = r ∧ w % 32 = r
/-- `add xr, xr, _` of 64 bits without a shift. -/
def AddTo (w r : Nat) : Prop := w / 2 ^ 22 = 0x244 ∧ w / 2 ^ 5 % 32 = r ∧ w % 32 = r

private theorem bit {n : Nat} {x y : BitVec n} (h : x = y) (k : Nat) : x.getLsbD k = y.getLsbD k := by rw [h]

private theorem high {r : BitVec 32} (low : r.toNat < 32) (k : Nat) (h : k < 32) (five : 5 ≤ k) : r[k] = false := by
  change r.toNat.testBit k = false
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le low (Nat.pow_le_pow_right (n := 2) (by decide) five))

private theorem page_bits (a r : BitVec 32) (low : r.toNat < 32) : a &&& 0x9f00001f#32 = 0x90000000#32 ||| r ↔
    a.extractLsb' 31 1 = 1#1 ∧ a.extractLsb' 24 5 = 16#5 ∧ a.extractLsb' 0 5 = r.extractLsb' 0 5 := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro k hk
    · have := bit h (31 + k); interval_cases k; simpa [high low] using this
    · have := bit h (24 + k); interval_cases k <;> simpa [high low] using this
    · have := bit h k; interval_cases k <;> simpa using this
  · rintro ⟨h1,h2,h3⟩
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have a1 := bit h1 (k - 31)
    have a2 := bit h2 (k - 24)
    have a3 := bit h3 k
    interval_cases k <;> simp [high low] at a1 a2 a3 ⊢ <;> assumption

private theorem page_mask (a : BitVec 32) : a &&& 0x9f000000#32 = 0x90000000#32 ↔
    a.extractLsb' 31 1 = 1#1 ∧ a.extractLsb' 24 5 = 16#5 := by
  constructor
  · intro h
    refine ⟨?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro k hk
    · have := bit h (31 + k); interval_cases k; simpa using this
    · have := bit h (24 + k); interval_cases k <;> simpa using this
  · rintro ⟨h1,h2⟩
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have a1 := bit h1 (k - 31)
    have a2 := bit h2 (k - 24)
    interval_cases k <;> simp at a1 a2 ⊢ <;> assumption

private theorem load_bits (a r : BitVec 32) (low : r.toNat < 32) : a &&& 0xffc003e0#32 = 0xf9400000#32 ||| (r <<< 5) ↔
    a.extractLsb' 22 10 = 0x3e5#10 ∧ a.extractLsb' 5 5 = r.extractLsb' 0 5 := by
  constructor
  · intro h
    refine ⟨?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro k hk
    · have := bit h (22 + k); interval_cases k <;> simpa [high low] using this
    · have := bit h (5 + k); interval_cases k <;> simpa using this
  · rintro ⟨h1,h2⟩
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have a1 := bit h1 (k - 22)
    have a2 := bit h2 (k - 5)
    interval_cases k <;> simp [high low] at a1 a2 ⊢ <;> assumption

private theorem add_mask (a : BitVec 32) : a &&& 0xffc00000#32 = 0x91000000#32 ↔ a.extractLsb' 22 10 = 0x244#10 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have := bit h (22 + k); interval_cases k <;> simpa using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have a1 := bit h (k - 22)
    interval_cases k <;> simp at a1 ⊢ <;> assumption

private theorem part (x : BitVec 32) (s n v : Nat) : x.extractLsb' s n = BitVec.ofNat n v ↔ x.toNat / 2 ^ s % 2 ^ n = v % 2 ^ n := by
  rw [← BitVec.toNat_inj,BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]

private theorem same (x y : BitVec 32) (s : Nat) : x.extractLsb' s 5 = y.extractLsb' 0 5 ↔ x.toNat / 2 ^ s % 32 = y.toNat % 32 := by
  rw [← BitVec.toNat_inj,BitVec.extractLsb'_toNat,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  simp

theorem register (w : Std.U32) : (w &&& 31#u32).val = w.val % 32 := by
  rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5

private theorem words {x y : Std.U32} : x = y ↔ x.bv = y.bv := UScalar.eq_equiv_bv_eq x y

theorem page_reg (a r : Std.U32) (low : r.val < 32) :
    (a &&& 2667577375#u32) = (2415919104#u32 ||| r) ↔ Adrp a.val r.val := by
  rw [words]
  refine (page_bits a.bv r.bv low).trans ?_
  rw [show (1#1 : BitVec 1) = BitVec.ofNat 1 1 from rfl,part,show (16#5 : BitVec 5) = BitVec.ofNat 5 16 from rfl,part,same]
  have := a.hmax
  change a.val < 2 ^ 32 at this
  change a.val / 2 ^ 31 % 2 ^ 1 = 1 % 2 ^ 1 ∧ a.val / 2 ^ 24 % 2 ^ 5 = 16 % 2 ^ 5 ∧ a.val / 2 ^ 0 % 32 = r.val % 32 ↔ _
  unfold Adrp
  omega

theorem page_only (a : Std.U32) : (a &&& 2667577344#u32) = 2415919104#u32 ↔ Adrp a.val (a.val % 32) := by
  rw [words]
  refine (page_mask a.bv).trans ?_
  rw [show (1#1 : BitVec 1) = BitVec.ofNat 1 1 from rfl,part,show (16#5 : BitVec 5) = BitVec.ofNat 5 16 from rfl,part]
  have := a.hmax
  change a.val < 2 ^ 32 at this
  change a.val / 2 ^ 31 % 2 ^ 1 = 1 % 2 ^ 1 ∧ a.val / 2 ^ 24 % 2 ^ 5 = 16 % 2 ^ 5 ↔ _
  unfold Adrp
  omega

theorem load_reg (a r s : Std.U32) (low : r.val < 32) (shifted : s.bv = r.bv <<< 5) :
    (a &&& 4290773984#u32) = (4181721088#u32 ||| s) ↔ a.val / 2 ^ 22 = 0x3e5 ∧ a.val / 2 ^ 5 % 32 = r.val := by
  have e : (4181721088#u32 ||| s).bv = 0xf9400000#32 ||| (r.bv <<< 5) := by rw [← shifted]; rfl
  refine words.trans ((iff_of_eq (congrArg ((a &&& 4290773984#u32).bv = ·) e)).trans ((load_bits a.bv r.bv low).trans ?_))
  rw [show (0x3e5#10 : BitVec 10) = BitVec.ofNat 10 0x3e5 from rfl,part,same]
  have := a.hmax
  change a.val < 2 ^ 32 at this
  change a.val / 2 ^ 22 % 2 ^ 10 = 0x3e5 % 2 ^ 10 ∧ a.val / 2 ^ 5 % 32 = r.val % 32 ↔ _
  omega

theorem add_only (a : Std.U32) : (a &&& 4290772992#u32) = 2432696320#u32 ↔ a.val / 2 ^ 22 = 0x244 := by
  rw [words]
  refine (add_mask a.bv).trans ?_
  rw [show (0x244#10 : BitVec 10) = BitVec.ofNat 10 0x244 from rfl,part]
  have := a.hmax
  change a.val < 2 ^ 32 at this
  change a.val / 2 ^ 22 % 2 ^ 10 = 0x244 % 2 ^ 10 ↔ _
  omega

end AdrWords
