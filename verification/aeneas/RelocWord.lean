import Straight

namespace RelocWord

def mask : BitVec 64 := 0x0000ffff000003ff#64

theorem mask_bits {i : Nat} (hi : i < 64) :
    mask.getLsbD i = decide (i < 10 ∨ 32 ≤ i ∧ i < 48) := by
  interval_cases i <;> decide

theorem sign (a : BitVec 64) (fit : (a + 32768#64) >>> 16 = 0#64) :
    (a <<< 48).sshiftRight 48 = a := by
  have bound := a.isLt
  have limited := congrArg BitVec.toNat fit
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add] at limited
  change (a.toNat + 32768) % 2^64 / 2^16 = 0 at limited
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight, BitVec.msb_eq_decide, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have reduce : a.toNat * 2^48 % 2^64 = (a.toNat % 2^16)*2^48 := Nat.mul_mod_mul_right (2^48) _ (2^16)
  rw [reduce]
  have range : a.toNat < 2^15 ∨ 2^64 - 2^15 ≤ a.toNat := by omega
  have p := Nat.mod_lt a.toNat (by decide : 2^16 > 0)
  have last : (a.toNat % 2^16)*2^48 / 2^48 = a.toNat % 2^16 := Nat.mul_div_cancel _ (by decide)
  have inv : (2^64 - 1 - (a.toNat % 2^16) * 2^48) / 2^48 = 65535 - a.toNat % 2^16 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [last,inv]
  rcases range with h|h
  · have m : a.toNat % 2^16 = a.toNat := Nat.mod_eq_of_lt (by omega)
    rw [m]
    simp only [decide_eq_true_eq]
    split <;> omega
  · have m : a.toNat % 2^16 = a.toNat - (2^64 - 65536) := by
      have q : a.toNat / 2^16 = 2^48 - 1 := by apply Nat.div_eq_of_lt_le <;> omega
      have := Nat.mod_add_div a.toNat (2^16)
      omega
    rw [m]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem recover (info off add : BitVec 64)
    (ok : (info &&& ~~~mask) ||| (off >>> 22) ||| ((add + 32768#64) >>> 16) = 0#64) :
    let word := info ||| (off <<< 10) ||| (add <<< 48)
    ((word.setWidth 32 >>> 10).setWidth 64 = off) ∧ word &&& mask = info ∧ word.sshiftRight 48 = add := by
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff] at ok
  obtain ⟨⟨shape, small⟩, signed⟩ := ok
  have gap (i : Nat) (hi : i < 64) (clear : ¬(i < 10 ∨ 32 ≤ i ∧ i < 48)) : info.getLsbD i = false := by
    have eq := congrArg (fun x : BitVec 64 => x.getLsbD i) shape
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, mask_bits hi, hi, clear, decide_true, decide_false, Bool.not_false, Bool.and_true, BitVec.getLsbD_zero] at eq
    exact eq
  have top (i : Nat) (hi : 22 ≤ i) : off.getLsbD i = false := by
    have eq := congrArg (fun x : BitVec 64 => x.getLsbD (i - 22)) small
    simp only [BitVec.getLsbD_ushiftRight, Nat.add_sub_of_le hi, BitVec.getLsbD_zero] at eq
    exact eq
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases sm : i < 22
    · rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_or, BitVec.getLsbD_or, gap (10+i) (by omega) (by omega)]
      simp [hi, show 10+i<32 by omega, show 10+i<48 by omega, show 10+i<64 by omega]
    · simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, top i (by omega), show ¬10+i<32 by omega]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, mask_bits hi, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases left : i < 10
    · simp [left, show i < 48 by omega]
    by_cases mid : 32 ≤ i ∧ i < 48
    · simp [mid, top (i-10) (by omega)]
    · simp [left, mid, gap i hi (by omega)]
  · have high (i : Nat) (lo : 48 ≤ i) (hi : i < 64) :
        (info ||| (off <<< 10)).getLsbD i = false := by
      simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, gap i hi (by omega), top (i-10) (by omega)]
    refine Eq.trans ?_ (sign add signed)
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    split
    · rename_i h
      rw [BitVec.getLsbD_or, high (48+i) (by omega) h, Bool.false_or]
    · rw [BitVec.getLsbD_or, high (64-1) (by decide) (by decide), Bool.false_or]

/-- The mask leaves the low ten bits and the sixteen bits starting at bit 32. -/
theorem mask_fits (x : BitVec 64) :
    x &&& ~~~mask = 0#64 ↔ (x.setWidth 32) >>> 10 = 0#32 ∧ x >>> 48 = 0#64 := by
  constructor
  · intro h
    have gap (i : Nat) (hi : i < 64) (clear : ¬(i < 10 ∨ 32 ≤ i ∧ i < 48)) : x.getLsbD i = false := by
      have eq := congrArg (fun y : BitVec 64 => y.getLsbD i) h
      simpa only [BitVec.getLsbD_and, BitVec.getLsbD_not, mask_bits hi, hi, clear,
        decide_true, decide_false, Bool.not_false, Bool.and_true, BitVec.getLsbD_zero] using eq
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
      by_cases small : 10 + i < 32
      · simp [gap (10 + i) (by omega) (by omega)]
      · simp [small]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_zero]
      by_cases small : 48 + i < 64
      · exact gap (48 + i) small (by omega)
      · exact BitVec.getLsbD_of_ge x _ (by omega)
  · rintro ⟨low, high⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, mask_bits hi, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
    by_cases keep : i < 10 ∨ 32 ≤ i ∧ i < 48
    · simp [keep]
    have clear : x.getLsbD i = false := by
      by_cases small : i < 32
      · have eq := congrArg (fun y : BitVec 32 => y.getLsbD (i-10)) low
        simpa [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.add_sub_of_le (by omega : 10 ≤ i), small] using eq
      · have eq := congrArg (fun y : BitVec 64 => y.getLsbD (i-48)) high
        simpa [BitVec.getLsbD_ushiftRight, Nat.add_sub_of_le (by omega : 48 ≤ i)] using eq
    simp [clear]

theorem fits (info off add : BitVec 64) :
    (info &&& ~~~mask) ||| (off >>> 22) ||| ((add + 32768#64) >>> 16) = 0#64 ↔
    off.toNat < 2 ^ 22 ∧ info.toNat / 2 ^ 32 < 2 ^ 16 ∧ info.toNat % 2 ^ 32 < 2 ^ 10 ∧
    -2 ^ 15 ≤ add.toInt ∧ add.toInt < 2 ^ 15 := by
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, mask_fits]
  have zero {n : Nat} (x : BitVec n) : x = 0#n ↔ x.toNat = 0 := by
    exact ⟨fun h => h ▸ rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  simp only [zero, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have := add.isLt
  split <;> omega
end RelocWord
