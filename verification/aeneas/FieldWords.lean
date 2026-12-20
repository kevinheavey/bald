import Aeneas

/-! Exact byte array conversion and little-endian round trips shared by
symbol table and relocation validation. -/
open Aeneas Aeneas.Std Result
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

end Evidence.Field
