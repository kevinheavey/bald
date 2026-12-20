import RelrEncode

/-! Exact ELF64 entries for two arbitrary addresses and for independent
slot choices in two adjacent bitmap windows. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open History

def pairOrder (a b : Nat) := if a = b then [a] else [min a b, max a b]

theorem orderedPair (a b : Nat) : canonical [a,b] = pairOrder a b := by
  change (if a < b then [a,b] else if a = b then [b] else [b,a]) = _
  unfold pairOrder
  split <;> split <;> simp <;> omega

def secondEntry (base last : Nat) :=
  if (last - base) % 8 = 0 ∧ last - base ≤ 504 then 2 ^ ((last - base) / 8) + 1
  else last

private theorem increasing (x y : Nat) (h : x < y) :
    Relr.encode 8 [x,y] = [x, secondEntry x y] := by
  have run := scanEncode_eq 8 (.inr rfl) [x,y] (by simp; omega)
  rw [orderedPair, pairOrder, ite_eq_right (by omega),
    Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)] at run
  rw [← run]
  have ne : x ≠ y := by omega
  by_cases hit : (y - x) % 8 = 0 ∧ y - x ≤ 504
  · have markEq : mark 8 (slots 8) (x + 8) y = some (2 ^ ((y - x) / 8 - 1)) := by
      rw [mark, ite_eq_left (by unfold slots; omega),
        show (y - (x + 8)) / 8 = (y - x) / 8 - 1 by omega]
    have pow : 2 * 2 ^ ((y - x) / 8 - 1) = 2 ^ ((y - x) / 8) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
      congr 1
      omega
    simp [scanEncode, scanPack, pairScan, skip, ne, markEq, secondEntry, hit, pow]
  · have miss : mark 8 (slots 8) (x + 8) y = none := by
      rw [mark, ite_eq_right (by unfold slots; omega)]
    rw [secondEntry, ite_eq_right hit]
    simp [scanEncode, scanPack, pairScan, skip, ne, miss]

theorem bitmapPair (base i : Nat) (h : i < 63) :
    Relr.encode 8 (canonical [base, base + 8 * (i + 1)]) =
      [base, 2 ^ (i + 1) + 1] := by
  rw [orderedPair, pairOrder, ite_eq_right (by omega),
    Nat.min_eq_left (by omega), Nat.max_eq_right (by omega), increasing _ _ (by omega)]
  simp [secondEntry, show 8 * (i + 1) ≤ 504 by omega]

theorem elf64Pair (a b : Std.U64) (ha : a.val % 2 = 0) (hb : b.val % 2 = 0) :
    bald_elf_relr.encode (Slice.from [a,b] (by scalar_tac)) .Eight ⦃ words _ =>
      let lo := min a.val b.val
      let hi := max a.val b.val
      words.val.map UScalar.val =
        if a.val = b.val then [lo] else [lo, secondEntry lo hi] ⦄ := by
  apply WP.spec_mono (encodeSites .Eight _ (by simp [ha, hb]))
  rintro ⟨words, _⟩ ⟨_, _, eq⟩
  simp only [WP.uncurry', eq]
  change Relr.encode 8 (canonical [a.val,b.val]) = _
  rw [orderedPair, pairOrder]
  by_cases same : a.val = b.val
  · simp [same, Relr.encode, pack]
  · rw [ite_eq_right same, ite_eq_right same, increasing _ _ (by omega)]

private theorem consecutive (base i j : Nat) (hi : i < 63) (hj : j < 63) :
    Relr.encode 8 (canonical [base, base + 8 * (1 + i), base + 8 * (64 + j)]) =
      [base, 2 ^ (i + 1) + 1, 2 ^ (j + 1) + 1] := by
  let x := base + 8 * (1 + i)
  let y := base + 8 * (64 + j)
  have first : mark 8 (slots 8) (base + 8) x = some (2 ^ i) := by
    rw [mark, ite_eq_left (by unfold slots x; omega), show (x - (base + 8)) / 8 = i by unfold x; omega]
  have miss : mark 8 (slots 8) (base + 8) y = none := by
    rw [mark, ite_eq_right (by unfold slots y; omega)]
  have last : mark 8 (slots 8) (base + 8 + slots 8 * 8) y = some (2 ^ j) := by
    rw [mark, ite_eq_left (by unfold slots y; omega),
      show (y - (base + 8 + slots 8 * 8)) / 8 = j by unfold slots y; omega]
  rw [← scanEncode_eq 8 (.inr rfl) [base,x,y] (by simp [x,y]; omega)]
  have ne : base ≠ x := by unfold x; omega
  simp [scanEncode, scanPack, pairScan, skip, ne, first, miss, last, Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_comm (2 ^ j) 2]

theorem elf64Windows (s : Slice Std.U64) (base : Nat) (i j : Fin 63)
    (sites : s.val.map UScalar.val =
      [base, base + 8 * (1 + i.val), base + 8 * (64 + j.val)])
    (even : base % 2 = 0) :
    bald_elf_relr.encode s .Eight ⦃ words _ =>
      words.val.map UScalar.val = [base, 2 ^ (i.val + 1) + 1, 2 ^ (j.val + 1) + 1] ⦄ := by
  have parity : ∀ x ∈ s.val, x.val % 2 = 0 := by
    intro x hx
    have h := List.mem_map_of_mem (f := UScalar.val) hx
    rw [sites] at h
    simp at h
    omega
  apply WP.spec_mono (encodeSites .Eight _ parity)
  rintro ⟨words, _⟩ ⟨_, _, eq⟩
  rw [sites, show (wordBytes .Eight).val = 8 by rfl] at eq
  exact eq.trans (consecutive _ _ _ i.isLt j.isLt)

#print axioms elf64Pair
#print axioms elf64Windows
end Relr.Extracted
