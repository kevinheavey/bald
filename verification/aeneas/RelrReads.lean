import BaldElfRelr.Funs
import RelrInput

/-! The same field proofs run against the RELR harness and the workspace
translation of Symbol::read. Slice bounds cover every width, including
the 24-byte unaligned RELA load. -/
open Aeneas Aeneas.Std Result
open bald_elf_relr.decode
namespace Relr.Extracted.Reader

theorem sliceEq (s : Slice Std.U8) (p n : Std.Usize) :
    slice s p n = ok (window s p.val n.val) := by
  have mx := s.property
  have add := Std.Usize.checked_add_bv_spec p n
  cases h : Std.Usize.checked_add p n with
  | none =>
    rw [h] at add
    change Std.Usize.max < p.val + n.val at add
    simp [slice, range_end, lift, h, core.option.Option.filter, core.option.Try.branch,
      core.option.FromResidual.from_residual, window, show ¬p.val + n.val ≤ s.val.length by omega]
  | some x =>
    rw [h] at add
    have e : x.val = p.val + n.val := add.2.1
    simp [slice, range_end, lift, h, core.option.Option.filter,
      range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
      core.option.Try.branch, core.option.FromResidual.from_residual, window, e,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index, List.slice]
    split_ifs <;> simp_all

theorem relaSlice (s : Slice Std.U8) (p : Std.Usize) :
    slice s p 24#usize = ok (window s p.val 24) := by
  simpa using sliceEq s p 24#usize

private theorem getField (s : Slice Std.U8) (pos n : Std.Usize)
    (fits : pos.val + n.val ≤ s.val.length) :
    ∃ (b : Slice Std.U8) (a : Std.Array Std.U8 n),
      slice s pos n = ok (some b) ∧
      core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 b = ok (.Ok a) ∧
      (BitVec.fromLEBytes (a.val.map Std.U8.bv)).toNat = field s pos.val n.val := by
  let bs := (s.val.drop pos.val).take n.val
  have size : bs.length = n.val := by simp [bs, show n.val ≤ s.val.length - pos.val by omega]
  refine ⟨.from bs (by have := s.property; omega), .from bs size, ?_, ?_, ?_⟩
  · rw [sliceEq, window, dite_eq_left fits]
  · simp [core.array.TryFromArrayCopySlice.try_from, size]
  · rw [little, List.map_map]
    simp [bs, field, Function.comp_def]

theorem read16 (s : Slice Std.U8) (pos : Std.Usize)
    (fits : pos.val + 2 ≤ s.val.length) :
    ∃ a, u16_at s pos = ok (some a) ∧ a.val = field s pos.val 2 := by
  obtain ⟨b, a, get, conv, bytes⟩ := getField s pos 2#usize (by simpa using fits)
  refine ⟨core.num.U16.from_le_bytes a, ?_, ?_⟩
  · simp [u16_at, read_u16_le, lift, core.option.Try.branch, get, conv, core.result.Result.ok]
  · change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp)).toNat = _
    rw [BitVec.toNat_cast]
    exact bytes

theorem read32 (s : Slice Std.U8) (pos : Std.Usize)
    (fits : pos.val + 4 ≤ s.val.length) :
    ∃ a, u32_at s pos = ok (some a) ∧ a.val = field s pos.val 4 := by
  obtain ⟨b, a, get, conv, bytes⟩ := getField s pos 4#usize (by simpa using fits)
  refine ⟨core.num.U32.from_le_bytes a, ?_, ?_⟩
  · simp [u32_at, read_u32_le, lift, core.option.Try.branch, get, conv, core.result.Result.ok]
  · change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp)).toNat = _
    rw [BitVec.toNat_cast]
    exact bytes

theorem read64 (s : Slice Std.U8) (pos : Std.Usize)
    (fits : pos.val + 8 ≤ s.val.length) :
    ∃ a, u64_at s pos = ok (some a) ∧ a.val = field s pos.val 8 := by
  obtain ⟨b, a, get, conv, bytes⟩ := getField s pos 8#usize (by simpa using fits)
  refine ⟨core.num.U64.from_le_bytes a, ?_, ?_⟩
  · simp [u64_at, read_u64_le, lift, core.option.Try.branch, get, conv, core.result.Result.ok]
  · change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp)).toNat = _
    rw [BitVec.toNat_cast]
    exact bytes

theorem short16 (s : Slice Std.U8) (pos : Std.Usize) (short : s.val.length < pos.val + 2) :
    u16_at s pos = ok none := by
  simp [u16_at, read_u16_le, sliceEq, window, Nat.not_le.mpr short,
    core.option.Try.branch, core.option.FromResidual.from_residual]

theorem short32 (s : Slice Std.U8) (pos : Std.Usize) (short : s.val.length < pos.val + 4) :
    u32_at s pos = ok none := by
  simp [u32_at, read_u32_le, sliceEq, window, Nat.not_le.mpr short,
    core.option.Try.branch, core.option.FromResidual.from_residual]

theorem short64 (s : Slice Std.U8) (pos : Std.Usize) (short : s.val.length < pos.val + 8) :
    u64_at s pos = ok none := by
  simp [u64_at, read_u64_le, sliceEq, window, Nat.not_le.mpr short,
    core.option.Try.branch, core.option.FromResidual.from_residual]

end Relr.Extracted.Reader
