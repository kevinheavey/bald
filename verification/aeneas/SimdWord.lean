import SimdScan

open Aeneas Aeneas.Std Result kernels

namespace WordScan

set_option maxHeartbeats 800000

private abbrev repeatedOne : Nat := 0x0101010101010101
private abbrev high : BitVec 64 := 0x8080808080808080#64
private abbrev flags (x : BitVec 64) := (x - 0x0101010101010101#64) &&& ~~~x &&& high

/-- All lower bytes are nonzero, so subtraction cannot borrow into byte i. -/
private theorem noBorrow (x i : Nat) (hi : i ≤ 8)
    (earlier : ∀ j < i, x / 256 ^ j % 256 ≠ 0) :
    repeatedOne % 256 ^ i ≤ x % 256 ^ i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have small : i < 8 := by omega
    have one : repeatedOne / 256 ^ i % 256 = 1 := by
      have : ∀ j : Fin 8, repeatedOne / 256 ^ j.val % 256 = 1 := by decide
      exact this ⟨i, small⟩
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ (x := x), one, Nat.mul_one]
    exact Nat.add_le_add (ih (by omega) (fun j hj => earlier j (by omega)))
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (earlier i (by omega))))

/-- Up to the first zero, the high bit marks exactly a zero byte. -/
private theorem setByte (x : BitVec 64) (i : Nat) (hi : i < 8)
    (earlier : ∀ j < i, x.toNat / 256 ^ j % 256 ≠ 0) :
    (flags x).getLsbD (8 * i + 7) = true ↔ x.toNat / 256 ^ i % 256 = 0 := by
  have hb := noBorrow x.toNat i (by omega) earlier
  have hm : high.getLsbD (8 * i + 7) = true := by
    have : ∀ j : Fin 8, high.getLsbD (8 * j.val + 7) = true := by decide
    exact this ⟨i, hi⟩
  have h : 8 * i + 7 < 64 := by omega
  simp only [flags, BitVec.getLsbD_and, BitVec.getLsbD_not, hm, h, decide_true,
    Bool.true_and, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true']
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, BitVec.toNat_sub, Nat.testBit_mod_two_pow]
  simp only [h, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
    decide_eq_false_iff_not]
  clear earlier hm h
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [repeatedOne] at hb ⊢ <;> omega

private theorem mark (i : Nat) (hi : i < 64) : high.getLsbD i = true → i % 8 = 7 := by
  have : ∀ j : Fin 64, high.getLsbD j.val = true → j.val % 8 = 7 := by decide
  exact this ⟨i, hi⟩

private theorem lowest (x : BitVec 64) (len : Nat) (h : len ≤ 8)
    (earlier : ∀ j < len, x.toNat / 256 ^ j % 256 ≠ 0)
    (hit : len < 8 → x.toNat / 256 ^ len % 256 = 0) :
    (flags x = 0#64 ↔ len = 8) ∧
    (flags x ≠ 0#64 → (flags x).ctz.toNat / 8 = len) := by
  have next : len < 8 → (flags x).getLsbD (8 * len + 7) = true :=
    fun hl => (setByte x len hl earlier).mpr (hit hl)
  have lower (hn : flags x ≠ 0#64) : len ≤ (flags x).ctz.toNat / 8 := by
    have ht : (flags x).ctz.toNat < 64 := BitVec.ctz_lt_iff_ne_zero.mpr hn
    have bit := BitVec.getLsbD_true_ctz_of_ne_zero hn
    have top : high.getLsbD (flags x).ctz.toNat = true := by
      rw [flags, BitVec.getLsbD_and, Bool.and_eq_true] at bit
      exact bit.2
    have hp := mark _ ht top
    by_contra! hl
    have hz := setByte x ((flags x).ctz.toNat / 8) (by omega) (fun j hj => earlier j (by omega))
    apply earlier _ hl
    exact hz.mp (by rwa [show 8 * ((flags x).ctz.toNat / 8) + 7 = (flags x).ctz.toNat by omega])
  constructor
  · constructor
    · intro hz
      by_contra! hn
      have bit := next (by omega)
      simp [hz] at bit
    · intro he
      by_contra hn
      have ht : (flags x).ctz.toNat < 64 := BitVec.ctz_lt_iff_ne_zero.mpr hn
      have := lower hn
      omega
  · intro hn
    apply Nat.le_antisymm _ (lower hn)
    by_contra! hl
    have ht : (flags x).ctz.toNat < 64 := BitVec.ctz_lt_iff_ne_zero.mpr hn
    have bit := next (by omega)
    have ne : (flags x).getLsbD (8 * len + 7) = false := BitVec.getLsbD_false_of_lt_ctz (by omega)
    simp [bit] at ne

/-- In a little-endian word, a subtraction borrow may mark a later
byte equal to 1. Only the first marked byte determines the result. -/
theorem first (word : Std.U64) (len : Nat) (h : len ≤ 8)
    (earlier : ∀ j < len, word.val / 256 ^ j % 256 ≠ 0)
    (hit : len < 8 → word.val / 256 ^ len % 256 = 0) :
    ∃ m, nul_mask word = ok m ∧ (m = 0#u64 ↔ len = 8) ∧
      (m ≠ 0#u64 → (Scan.offset m).val / 8 = len) := by
  let m : Std.U64 := core.num.U64.wrapping_sub word 0x0101010101010101#u64
    &&& ~~~word &&& 0x8080808080808080#u64
  have value : m.bv = flags word.bv := by
    simp [m, flags, high]
  have zero : m = 0#u64 ↔ flags word.bv = 0#64 := by
    rw [← value]
    constructor
    · intro he
      rw [he]
      rfl
    · intro he
      apply UScalar.eq_of_val_eq
      simp [UScalar.val, he]
  obtain ⟨empty, found⟩ := lowest word.bv len h earlier hit
  refine ⟨m, by simp [nul_mask, m, lift], zero.trans empty, ?_⟩
  intro hm
  rw [(Scan.ctz m hm).1, value]
  exact found (mt zero.mpr hm)

#print axioms first
end WordScan
