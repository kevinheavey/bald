import FieldArithmetic

/-! Relate the bytes that the Rust decoder receives to an unsigned
payload, then derive the signed interpretation from the same bits. -/
open Aeneas Aeneas.Std Result operands
namespace Evidence.Field

abbrev Four := Std.Array Std.U8 4#usize
abbrev Eight := Std.Array Std.U8 8#usize

theorem asArray {n : Std.Usize} (a : Std.Array Std.U8 n) :
    core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 a.to_slice = ok (.Ok a) := by
  simp [Std.Array.to_slice, core.array.TryFromArrayCopySlice.try_from]

private theorem castNat {m n : Nat} (h : m = n) (x : BitVec m) :
    (x.cast h).toNat = x.toNat := by subst n; rfl

theorem read32 (x : Std.U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  change ((BitVec.fromLEBytes ((core.num.U32.to_le_bytes x).val.map Std.U8.bv)).cast
    (by simp) : BitVec 32).toNat = _
  rw [castNat,core.num.U32.to_le_bytes,Array.from_val,List.map_map]
  change (BitVec.fromLEBytes (x.bv.toLEBytes.map id)).toNat = _
  rw [List.map_id,BitVec.fromLEBytes_toLEBytes (by decide),castNat]
  rfl

theorem read64 (x : Std.U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  change ((BitVec.fromLEBytes ((core.num.U64.to_le_bytes x).val.map Std.U8.bv)).cast
    (by simp) : BitVec 64).toNat = _
  rw [castNat,core.num.U64.to_le_bytes,Array.from_val,List.map_map]
  change (BitVec.fromLEBytes (x.bv.toLEBytes.map id)).toNat = _
  rw [List.map_id,BitVec.fromLEBytes_toLEBytes (by decide),castNat]
  rfl

def offset (a : Four) : Std.I64 :=
  core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a)

theorem signRead (a : Four) : (offset a).val = sign (core.num.U32.from_le_bytes a).val := by
  rw [offset,core.convert.num.FromI64I32.from_val_eq]
  let b : BitVec 32 := (core.num.U32.from_le_bytes a).bv
  change b.toInt = sign b.toNat
  rw [BitVec.toInt_eq_toNat_cond,sign]
  split_ifs <;> omega

theorem value32 (a : Four) :
    (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes a)).val =
      word (core.num.U32.from_le_bytes a).val := by
  rw [core.convert.num.FromU64U32.from_val_eq]
  have h : (core.num.U32.from_le_bytes a).val < 4294967296 := by scalar_tac
  unfold word
  omega

theorem value64 (x : Std.U64) : x.val = word x.val := by
  have h : x.val < 18446744073709551616 := by scalar_tac
  unfold word
  omega

theorem tested (x s : Std.U64) (P : Prop) :
    (ok (some x) ⦃ r => r = some s ↔ P ⦄) ↔ (x.val = s.val ↔ P) := by
  rw [WP.spec_ok,Option.some.injEq]
  exact iff_congr ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩ Iff.rfl

end Evidence.Field
