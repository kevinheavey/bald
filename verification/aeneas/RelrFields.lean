import RelrReads

/-! Fixed-width little-endian fields in the ELF64 header, program headers
and dynamic rows. The bounds are on the file, before conversion to usize. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Reader
open decode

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
