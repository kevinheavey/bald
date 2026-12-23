import LeFields

/-! What a relocation writes, as lists of bytes. Every write of the x86-64
applier is a `List.setSlice!` that stays inside the section. -/
open Aeneas Aeneas.Std Result
namespace Apply

def byte (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 n⟩

/-- The low `w` bytes of a number, the lowest first. -/
def little : Nat → Nat → List Std.U8
  | 0, _ => []
  | w + 1, n => byte n :: little w (n / 256)

theorem little_length (w n : Nat) : (little w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [little, ih]

theorem byte_val (b : Std.U8) : byte b.val = b := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  exact BitVec.ofNat_toNat 8 b.bv |>.trans (BitVec.setWidth_eq _)

theorem byte_add (b : Std.U8) (n : Nat) : byte (b.val + 256 * n) = b := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  apply BitVec.eq_of_toNat_eq
  have small : b.bv.toNat < 2 ^ 8 := b.bv.isLt
  change (b.bv.toNat + 256 * n) % 2 ^ 8 = b.bv.toNat
  omega

/-- Bytes are the digits of their value. -/
theorem little_unsigned (l : List Std.U8) : little l.length (Stub.unsigned l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have small : b.val < 256 := b.bv.isLt
    rw [List.length_cons, little, Stub.unsigned, byte_add, show (b.val + 256 * Stub.unsigned l) / 256 = Stub.unsigned l by omega, ih]

theorem bytes16 (v : Std.U16) : (core.num.U16.to_le_bytes v).val = little 2 v.val := by
  conv_lhs => rw [← little_unsigned (core.num.U16.to_le_bytes v).val]
  rw [LeFields.value16, (core.num.U16.to_le_bytes v).property]; rfl
theorem bytes32 (v : Std.U32) : (core.num.U32.to_le_bytes v).val = little 4 v.val := by
  conv_lhs => rw [← little_unsigned (core.num.U32.to_le_bytes v).val]
  rw [LeFields.value32, (core.num.U32.to_le_bytes v).property]; rfl
theorem bytes64 (v : Std.U64) : (core.num.U64.to_le_bytes v).val = little 8 v.val := by
  conv_lhs => rw [← little_unsigned (core.num.U64.to_le_bytes v).val]
  rw [LeFields.value64, (core.num.U64.to_le_bytes v).property]; rfl

/-- A read of one byte, whatever the list holds elsewhere. -/
theorem fetch (s : Slice Std.U8) (i : Std.Usize) (b : Std.U8) (h : s.val[i.val]? = some b) :
    Slice.index_usize s i = ok b := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, h]

private theorem single (l : List Std.U8) (i : Nat) (b : Std.U8) (h : i < l.length) : l.set i b = l.setSlice! i [b] := by
  have one : min 1 (l.length - i) = 1 := by omega
  simp only [List.setSlice!, List.length_cons, List.length_nil, Nat.zero_add, one, List.take_succ_cons, List.take_zero]
  rw [List.set_eq_take_append_cons_drop, ite_eq_left h, List.append_assoc]
  rfl

/-- `dst[i] = b`, by either of the two operations Aeneas uses. -/
theorem update (s : Slice Std.U8) (i : Std.Usize) (b : Std.U8) (h : i.val < s.val.length) :
    ∃ t, Slice.update s i b = ok t ∧ t.val = s.val.setSlice! i.val [b] := by
  obtain ⟨t, run, rfl⟩ := Straight.result (Slice.update_spec s i b h)
  exact ⟨_, run, by rw [Slice.set_val_eq, single _ _ _ h]⟩

theorem index_mut (s : Slice Std.U8) (i : Std.Usize) (h : i.val < s.val.length) :
    ∃ b back, Slice.index_mut_usize s i = ok (b, back) ∧ s.val[i.val]? = some b ∧
      ∀ c, (back c).val = s.val.setSlice! i.val [c] := by
  obtain ⟨⟨b, back⟩, run, is, rfl⟩ := Straight.result (Slice.index_mut_usize_spec s i h)
  exact ⟨b, _, run, by rw [is]; exact List.getElem?_eq_getElem h, fun c => by rw [Slice.set_val_eq, single _ _ _ h]⟩

/-- `dst[a..b].copy_from_slice(data)`. -/
theorem copy (s data : Slice Std.U8) (a b : Std.Usize) (order : a.val ≤ b.val) (size : data.val.length = b.val - a.val)
    (room : b.val ≤ s.val.length) :
    ∃ old back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
        {start := a, «end» := b} = ok (old, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 old data = ok data ∧
      (back data).val = s.val.setSlice! a.val data.val := by
  obtain ⟨⟨old, back⟩, cut, _, len, put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ s order room)
  obtain ⟨c, copy, same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 old data
    (len.trans size.symm))
  subst same
  exact ⟨old, back, cut, copy, by rw [put, Slice.setSlice!_val]⟩

/-- Shifts of a byte by a constant, as a build without overflow checks has them. -/
theorem shr1 (b : Std.U8) : Std.U8.wrapping_shr b (IScalar.hcast .U32 1#i32) = ⟨b.bv >>> 1⟩ := rfl
theorem shr2 (b : Std.U8) : Std.U8.wrapping_shr b (IScalar.hcast .U32 2#i32) = ⟨b.bv >>> 2⟩ := rfl
theorem shr3 (b : Std.U8) : Std.U8.wrapping_shr b (IScalar.hcast .U32 3#i32) = ⟨b.bv >>> 3⟩ := rfl
theorem shl1 (b : Std.U8) : Std.U8.wrapping_shl b (IScalar.hcast .U32 1#i32) = ⟨b.bv <<< 1⟩ := rfl
theorem shl3 (b : Std.U8) : Std.U8.wrapping_shl b (IScalar.hcast .U32 3#i32) = ⟨b.bv <<< 3⟩ := rfl

end Apply
