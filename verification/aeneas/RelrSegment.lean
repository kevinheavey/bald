import RelrFields
import RelrWire

/-! The 56-byte program header writer and reader in the replacement
linker. Preserve all seven fields, including both sizes. The writer
also repeats the virtual address in the physical address lane. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Reader
open decode

def segmentBytes (r : Segment) : List Nat :=
  octets 4 r.kind.val ++ octets 4 r.flags.val ++ octets 8 r.offset.val ++
    octets 8 r.vaddr.val ++ octets 8 r.vaddr.val ++ octets 8 r.filesz.val ++
    octets 8 r.memsz.val ++ octets 8 r.align.val

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
@[step] private theorem put32 (s : Slice Std.U8) (p : Std.Usize) (v : Std.U32)
    (room : p.val + 4 ≤ s.val.length) :
    put_header s p v ⦃ b => b = s.setSlice! p.val (core.num.U32.to_le_bytes v).val ⦄ := by
  unfold put_header
  step
  have hi : i.val = p.val + 4 := by
    first
    | exact i_post
    | have fit : p.val + 4 < Std.Usize.size := by scalar_tac
      simp [i_post, Std.Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt fit]
  step*
  simp [*, Array.to_slice, core.num.U32.to_le_bytes]

set_option maxHeartbeats 2500000 in
theorem encodeSegment (r : Segment) :
    r.encode ⦃ a => a.val.map UScalar.val = segmentBytes r ⦄ := by
  unfold Segment.encode
  simp only [Array.to_slice_mut, lift, bind_ok]
  step*
  simp [*, Slice.setSlice!, Array.to_slice, List.setSlice!, Edit.unsigned, octets32,
    segmentBytes, octets]

theorem headerRoundTrip (s : Slice Std.U8) (pos : Std.Usize) (r : Segment)
    (a : Std.Array Std.U8 56#usize) (write : r.encode = ok a)
    (stored : (s.val.drop pos.val).take 56 = a.val) :
    Segment.read s pos = ok (some r) := by
  have size : pos.val + 56 ≤ s.val.length := by
    have h := congrArg List.length stored
    simp at h
    omega
  have h := encodeSegment r
  rw [write, WP.spec_ok, ← stored] at h
  have read (i n : Nat) {ty : UScalarTy} (x : UScalar ty)
      (room : i + n ≤ 56) (small : x.val < 256 ^ n)
      (wire : ((segmentBytes r).drop i).take n = octets n x.val) :
      scalar (field s (pos.val + i) n) = x := by
    have part := congrArg value wire
    rw [octetsValue n x.val small, ← h] at part
    simp [← List.map_drop, ← List.map_take, List.drop_take, List.drop_drop, List.take_take,
      show n ≤ 56 - i by omega] at part
    rw [field, part, asScalar]
  rw [segmentRead _ _ size, segment]
  have kind := read 0 4 r.kind (by decide) r.kind.bv.isLt rfl
  rw [Nat.add_zero] at kind
  rw [kind, read 4 4 r.flags (by decide) r.flags.bv.isLt rfl,
    read 8 8 r.offset (by decide) r.offset.bv.isLt rfl,
    read 16 8 r.vaddr (by decide) r.vaddr.bv.isLt rfl,
    read 32 8 r.filesz (by decide) r.filesz.bv.isLt rfl,
    read 40 8 r.memsz (by decide) r.memsz.bv.isLt rfl,
    read 48 8 r.align (by decide) r.align.bv.isLt rfl]

#print axioms encodeSegment
#print axioms headerRoundTrip
end Relr.Extracted.Reader
