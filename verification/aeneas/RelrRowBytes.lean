import RelrRelaRead

/-! X129. ELF64 RELA records at any offset, including unaligned and
truncated rows. The residual path must preserve all 24 original bytes. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Mixed
open decode Edit Reader Replay

private theorem restore (xs : List Std.U8) :
    octets xs.length (value (xs.map UScalar.val)) = xs.map UScalar.val := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have small : x.val < 256 := UScalar.hmax x
    rw [List.map_cons, List.length_cons, value, octets, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt small, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt small,
      Nat.zero_add, ih]

private theorem restoreField (s : Bytes) (p n : Nat) (fits : p + n ≤ s.val.length) :
    octets n (field s p n) = ((s.val.drop p).take n).map UScalar.val := by
  have e := restore ((s.val.drop p).take n)
  simpa only [field, List.length_take, List.length_drop, Nat.min_eq_left (show n ≤ s.val.length - p by omega)]
    using e

private theorem merge (s : Bytes) (p n m : Nat) :
    ((s.val.drop p).take n).map UScalar.val ++
      ((s.val.drop (p+n)).take m).map UScalar.val =
    ((s.val.drop p).take (n+m)).map UScalar.val := by
  rw [← List.map_append, ← List.drop_drop, List.take_add]

theorem rawBytes (s : Bytes) (p : Nat) (fits : p + 24 ≤ s.val.length) :
    wire (readRow s p) = ((s.val.drop p).take 24).map UScalar.val := by
  have lo (i : Nat) : (scalar (field s i 4) : Std.U32).val = field s i 4 :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show field s i 4 < 2^32 from fieldBound s i 4))
  have hi : (BitVec.ofNat 64 (field s (p+16) 8)).toNat = field s (p+16) 8 :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show field s (p+16) 8 < 2^64 from fieldBound s _ 8))
  rw [wire, infoLayout, ← List.append_assoc]
  simp only [readRow, word64, lo, hi]
  rw [restoreField s p 8 (by omega), restoreField s (p+8) 4 (by omega),
      restoreField s (p+12) 4 (by omega), restoreField s (p+16) 8 (by omega),
      merge s p 8 4, merge s p 12 4, merge s p 16 8]

/-- The converse of roundTrip. Decode the original bytes before encoding.
This applies to arbitrary input, including negative addends. -/
theorem readBack (s : Bytes) (p : Std.Usize) :
    Rela.read s p ⦃ row =>
      if p.val + 24 ≤ s.val.length then
        ∃ r, row = some r ∧ r = readRow s p.val ∧
          r.encode ⦃ a => a.val.map UScalar.val = ((s.val.drop p.val).take 24).map UScalar.val ⦄
      else row = none ⦄ := by
  rw [readAt, WP.spec_ok]
  split
  · rename_i h
    refine ⟨_, rfl, rfl, WP.spec_mono (encodeRow _) ?_⟩
    exact fun _ eq => eq.trans (rawBytes s p.val h)
  · rfl

#print axioms readBack
end Relr.Extracted.Mixed
