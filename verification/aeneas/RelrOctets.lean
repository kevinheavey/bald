import Aeneas
import RelrCodec

/-! List representation of little-endian stores shared by the Rust writers. -/
open Aeneas Aeneas.Std
namespace Relr.Extracted

open Result

private theorem allEq (xs ys : List Std.U8) (h : xs.length = ys.length) :
    List.allM (fun (x, y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys) =
      ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp at h
      simp [ih ys h]
      split <;> simp_all; rfl

theorem equalBytes {n : Std.Usize} (s : Slice Std.U8) (a : Std.Array Std.U8 n) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (s.val = a.val)) := by
  unfold core.array.equality.SliceArray.eq
  split
  · exact allEq _ _ (by assumption)
  · rename_i h
    simp [show s.val ≠ a.val from fun e => h (congrArg List.length e)]

theorem Reader.little (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes bs).toNat = value (bs.map BitVec.toNat) := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rw [BitVec.fromLEBytes, BitVec.toNat_or, List.map_cons, value,
      BitVec.toNat_setWidth_of_le (by simp), BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth_of_le (by simp), Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    · rw [ih, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt x.isLt, Nat.add_comm]
    · rw [List.length_cons, Nat.mul_succ 8 xs.length, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (BitVec.fromLEBytes xs).isLt (by decide)

theorem little {w : Nat} (b : BitVec w) (n : Nat) (le : n * 8 ≤ w) :
    (b.toLEBytes.take n).map BitVec.toNat = octets n b.toNat := by
  induction n generalizing w with
  | zero => simp [octets]
  | succ n ih =>
    rw [BitVec.toLEBytes, ite_eq_left (by omega), List.take_succ_cons, List.map_cons, octets,
      ih _ (by omega)]
    have fit : (b >>> 8).toNat < 2 ^ (w - 8) := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide),
        ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact b.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt fit,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem octets32 (x : Std.U32) :
    (core.num.U32.to_le_bytes x).val.map UScalar.val = octets 4 x.val := by
  rw [core.num.U32.to_le_bytes, Array.from_val, List.map_map]
  have h : x.bv.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
  have eq := little x.bv 4 (by decide)
  rw [List.take_of_length_le (Nat.le_of_eq h)] at eq
  exact eq

namespace Edit

private theorem little64 (b : BitVec 64) :
    b.toLEBytes.map BitVec.toNat = octets 8 b.toNat := by
  have h : b.toLEBytes.length = 8 := by simp [BitVec.toLEBytes_length]
  simpa only [List.take_of_length_le (Nat.le_of_eq h)] using little b 8 (by decide)

theorem unsigned (x : Std.U64) :
    (core.num.U64.to_le_bytes x).val.map UScalar.val = octets 8 x.val := by
  rw [core.num.U64.to_le_bytes, Array.from_val, List.map_map]
  exact little64 x.bv

theorem signed (x : Std.I64) :
    (core.num.I64.to_le_bytes x).val.map UScalar.val = octets 8 x.bv.toNat := by
  rw [core.num.I64.to_le_bytes, Array.from_val, List.map_map]
  exact little64 x.bv

end Edit
end Relr.Extracted
