import BaldElfRelr.Funs
import RelrOctets

/-! Fixed-width little-endian fields in the ELF64 header, program headers
and dynamic rows. The bounds are on the file, before conversion to usize. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Reader
open decode

def field (s : Slice Std.U8) (pos width : Nat) : Nat :=
  value (((s.val.drop pos).take width).map UScalar.val)

private theorem getField (s : Slice Std.U8) (pos n : Std.Usize)
    (fits : pos.val + n.val ≤ s.val.length) :
    ∃ (stop : Std.Usize) (b : Slice Std.U8) (a : Std.Array Std.U8 n),
      Std.Usize.checked_add pos n = some stop ∧
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        s ⟨pos, stop⟩ = ok (some b) ∧
      core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 b = ok (.Ok a) ∧
      a.val = (s.val.drop pos.val).take n.val := by
  have max := s.property
  have check := Std.Usize.checked_add_bv_spec pos n
  cases h : Std.Usize.checked_add pos n with
  | none =>
    rw [h] at check
    change Std.Usize.max < pos.val + n.val at check
    omega
  | some stop =>
    rw [h] at check
    have eq : stop.val = pos.val + n.val := check.2.1
    have len : n.val ≤ s.val.length - pos.val := by omega
    let bs := (s.val.drop pos.val).take n.val
    have size : bs.length = n.val := by simp [bs, len]
    refine ⟨stop, .from bs (by omega), .from bs size, rfl, ?_, ?_, by simp [bs]⟩
    · simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
        eq, fits, List.slice, bs]
    · simp [core.array.TryFromArrayCopySlice.try_from, size]

theorem read16 (s : Slice Std.U8) (pos : Std.Usize)
    (fits : pos.val + 2 ≤ s.val.length) :
    ∃ a, u16_at s pos = ok (some a) ∧ a.val = field s pos.val 2 := by
  obtain ⟨stop, b, a, add, get, conv, bytes⟩ := getField s pos 2#usize (by simpa using fits)
  refine ⟨core.num.U16.from_le_bytes a, ?_, ?_⟩
  · simp [u16_at, lift, core.option.Try.branch, add, get, conv, core.result.Result.ok]
  · change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp)).toNat = _
    rw [BitVec.toNat_cast, little, List.map_map, bytes]
    simp [field, Function.comp_def]

theorem read32 (s : Slice Std.U8) (pos : Std.Usize)
    (fits : pos.val + 4 ≤ s.val.length) :
    ∃ a, u32_at s pos = ok (some a) ∧ a.val = field s pos.val 4 := by
  obtain ⟨stop, b, a, add, get, conv, bytes⟩ := getField s pos 4#usize (by simpa using fits)
  refine ⟨core.num.U32.from_le_bytes a, ?_, ?_⟩
  · simp [u32_at, lift, core.option.Try.branch, add, get, conv, core.result.Result.ok]
  · change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp)).toNat = _
    rw [BitVec.toNat_cast, little, List.map_map, bytes]
    simp [field, Function.comp_def]

theorem read64 (s : Slice Std.U8) (pos : Std.Usize)
    (fits : pos.val + 8 ≤ s.val.length) :
    ∃ a, u64_at s pos = ok (some a) ∧ a.val = field s pos.val 8 := by
  obtain ⟨stop, b, a, add, get, conv, bytes⟩ := getField s pos 8#usize (by simpa using fits)
  refine ⟨core.num.U64.from_le_bytes a, ?_, ?_⟩
  · simp [u64_at, lift, core.option.Try.branch, add, get, conv, core.result.Result.ok]
  · change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp)).toNat = _
    rw [BitVec.toNat_cast, little, List.map_map, bytes]
    simp [field, Function.comp_def]


def scalar {ty : UScalarTy} (n : Nat) : UScalar ty := ⟨BitVec.ofNat _ n⟩

theorem asScalar {ty : UScalarTy} (x : UScalar ty) : scalar x.val = x := by
  unfold scalar
  rw [UScalar.val, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem timesSize (x y : Std.Usize) (fits : x.val * y.val ≤ Std.Usize.max) :
    (x * y : Result Std.Usize) = ok (x.wrapping_mul y) ∧ (x.wrapping_mul y).val = x.val * y.val := by
  have val : (x.wrapping_mul y).val = x.val * y.val := by
    rw [Std.Usize.wrapping_mul_val_eq, Nat.mod_eq_of_lt]
    rw [UScalar.size_def]
    rw [Std.Usize.max_def, Std.Usize.numBits_def] at fits
    have : 0 < 2 ^ UScalarTy.Usize.numBits := by positivity
    omega
  have spec := UScalar.mul_spec (x := x) (y := y) (by rw [UScalar.max_USize_eq]; exact fits)
  refine ⟨?_, val⟩
  cases e : (x * y : Result Std.Usize) <;> rw [e] at spec <;> simp at spec
  exact congrArg ok (UScalar.val_eq_imp _ _ (by omega))

theorem plusSize (x y : Std.Usize) (h : x.val + y.val ≤ Std.Usize.max) :
    (x + y : Result Std.Usize) = ok (Std.Usize.wrapping_add x y) ∧
    (Std.Usize.wrapping_add x y).val = x.val + y.val := by
  have v : (Std.Usize.wrapping_add x y).val = x.val + y.val := by
    rw [Std.Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt]
    rw [UScalar.size_def]
    rw [Std.Usize.max_def, Std.Usize.numBits_def] at h
    have pos : 0 < 2 ^ UScalarTy.Usize.numBits := by positivity
    omega
  refine ⟨?_, v⟩
  have spec := UScalar.add_spec (x := x) (y := y) (by rw [UScalar.max_USize_eq]; exact h)
  cases e : (x + y : Result Std.Usize) <;> rw [e] at spec <;> simp at spec
  exact congrArg ok (UScalar.val_eq_imp _ _ (spec.trans v.symm))

def segment (s : Slice Std.U8) (p : Nat) : Segment :=
  ⟨scalar (field s p 4), scalar (field s (p+4) 4), scalar (field s (p+8) 8),
   scalar (field s (p+16) 8), scalar (field s (p+32) 8),
   scalar (field s (p+40) 8), scalar (field s (p+48) 8)⟩

-- Only the checked build uses the addition hypotheses.
set_option linter.unusedSimpArgs false in
theorem segmentRead (s : Slice Std.U8) (pos : Std.Usize)
    (fits : pos.val + 56 ≤ s.val.length) :
    Segment.read s pos = ok (some (segment s pos.val)) := by
  have bound := s.property
  obtain ⟨k, rk, vk⟩ := read32 s pos (by omega)
  obtain ⟨a4, b4⟩ := plusSize pos 4#usize (by simp; omega)
  obtain ⟨x4, r4, v4⟩ := read32 s (Std.Usize.wrapping_add pos 4#usize) (by simp [b4]; omega)
  simp [b4] at v4
  obtain ⟨a8, b8⟩ := plusSize pos 8#usize (by simp; omega)
  obtain ⟨x8, r8, v8⟩ := read64 s (Std.Usize.wrapping_add pos 8#usize) (by simp [b8]; omega)
  simp [b8] at v8
  obtain ⟨a16, b16⟩ := plusSize pos 16#usize (by simp; omega)
  obtain ⟨x16, r16, v16⟩ := read64 s (Std.Usize.wrapping_add pos 16#usize) (by simp [b16]; omega)
  simp [b16] at v16
  obtain ⟨a32, b32⟩ := plusSize pos 32#usize (by simp; omega)
  obtain ⟨x32, r32, v32⟩ := read64 s (Std.Usize.wrapping_add pos 32#usize) (by simp [b32]; omega)
  simp [b32] at v32
  obtain ⟨a40, b40⟩ := plusSize pos 40#usize (by simp; omega)
  obtain ⟨x40, r40, v40⟩ := read64 s (Std.Usize.wrapping_add pos 40#usize) (by simp [b40]; omega)
  simp [b40] at v40
  obtain ⟨a48, b48⟩ := plusSize pos 48#usize (by simp; omega)
  obtain ⟨x48, r48, v48⟩ := read64 s (Std.Usize.wrapping_add pos 48#usize) (by simp [b48]; omega)
  simp [b48] at v48
  simp [Segment.read, core.option.Try.branch, lift, segment, rk, r4, r8, r16, r32, r40, r48,
    a4, a8, a16, a32, a40, a48, ← vk,
    ← v4, ← v8, ← v16, ← v32, ← v40, ← v48, asScalar]

#print axioms segmentRead
end Relr.Extracted.Reader
