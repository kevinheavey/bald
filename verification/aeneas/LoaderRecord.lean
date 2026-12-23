import LeFields
import ElfIncrLoader

/-! One row of the cached directory of loader sites: 24 bytes which name a
relocation, its address and its place in the image. -/
open Aeneas Aeneas.Std Result bald_elf_incr_loader
set_option linter.unusedSimpArgs false

namespace Loader

abbrev Bytes := List Std.U8
abbrev Row := Std.Array Std.U8 24#usize
abbrev Site := LoaderSite Std.U64

def b32 (v : Std.U32) : Bytes := (core.num.U32.to_le_bytes v).val
def b64 (v : Std.U64) : Bytes := (core.num.U64.to_le_bytes v).val

theorem l32 (v : Std.U32) : (b32 v).length = 4 := by simp [b32]
theorem l64 (v : Std.U64) : (b64 v).length = 8 := by simp [b64]

/-- The bytes of a row. A packed site has all ones for its offset. -/
def layout (s : Site) : Bytes := b32 s.section ++ (b32 s.ordinal ++ (b64 s.address ++ b64 (s.row.getD core.num.U64.MAX)))

/-- The offset reserved for packed sites names no row. -/
def Plain (s : Site) : Prop := s.row ≠ some core.num.U64.MAX

theorem layout_length (s : Site) : (layout s).length = 24 := by simp [layout, l32, l64]

private theorem to_bv (l : Bytes) : (l.map Std.U8.bv).map (@UScalar.mk .U8) = l := by
  rw [List.map_map]; exact List.map_id _

theorem from32 (a : Std.Array Std.U8 4#usize) (v : Std.U32) (h : a.val = b32 v) : core.num.U32.from_le_bytes a = v := by
  apply UScalar.eq_of_val_eq
  rw [Stub.word32, h]
  exact LeFields.value32 v

theorem from64 (a : Std.Array Std.U8 8#usize) (v : Std.U64) (h : a.val = b64 v) : core.num.U64.from_le_bytes a = v := by
  apply UScalar.eq_of_val_eq
  rw [Stub.word64, h]
  exact LeFields.value64 v

theorem unsigned_inj (a b : Bytes) (len : a.length = b.length) (h : Stub.unsigned a = Stub.unsigned b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp at len ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [Stub.unsigned] at h
      have hx : x.val < 256 := x.hBounds
      have hy : y.val < 256 := y.hBounds
      rw [UScalar.eq_of_val_eq (show x.val = y.val by omega), ih ys (by simpa using len) (by omega)]

theorem back32 (l : Bytes) (h : l.length = 4) : ∃ v, b32 v = l := by
  refine ⟨core.num.U32.from_le_bytes (.from l (by simp [h])), unsigned_inj _ _ (by rw [l32, h]) ?_⟩
  rw [b32, LeFields.value32, Stub.word32, Array.from_val]

theorem back64 (l : Bytes) (h : l.length = 8) : ∃ v, b64 v = l := by
  refine ⟨core.num.U64.from_le_bytes (.from l (by simp [h])), unsigned_inj _ _ (by rw [l64, h]) ?_⟩
  rw [b64, LeFields.value64, Stub.word64, Array.from_val]

/-- Any 24 bytes are the row of one site. -/
theorem row_site (r : Bytes) (h : r.length = 24) : ∃ s, Plain s ∧ layout s = r := by
  obtain ⟨a, ia⟩ := back32 (r.take 4) (by rw [List.length_take]; omega)
  obtain ⟨b, ib⟩ := back32 ((r.drop 4).take 4) (by rw [List.length_take, List.length_drop]; omega)
  obtain ⟨c, ic⟩ := back64 ((r.drop 8).take 8) (by rw [List.length_take, List.length_drop]; omega)
  obtain ⟨d, id⟩ := back64 (r.drop 16) (by rw [List.length_drop]; omega)
  have whole : b32 a ++ (b32 b ++ (b64 c ++ b64 d)) = r := by
    have e1 := List.take_append_drop 8 (r.drop 8)
    have e2 := List.take_append_drop 4 (r.drop 4)
    rw [List.drop_drop] at e1 e2
    rw [ia, ib, ic, id, e1, e2, List.take_append_drop]
  by_cases m : d = core.num.U64.MAX
  · exact ⟨⟨a, b, c, none⟩, by simp [Plain], by rw [← whole, m]; rfl⟩
  · exact ⟨⟨a, b, c, some d⟩, by simpa [Plain] using m, whole⟩

theorem from_slice {n : Std.Usize} (s : Slice Std.U8) (h : s.val.length = n.val) :
    ∃ a : Std.Array Std.U8 n, core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 s = ok (.Ok a) ∧ a.val = s.val := by
  have h' : s.length = n := by simp [Slice.length, h]
  refine ⟨.from s.val (by simp [h]), ?_, by simp⟩
  unfold core.array.TryFromArrayCopySlice.try_from
  exact dite_eq_left h'

theorem number_exact (s : Slice Std.U8) (v : Std.U64) (h : s.val = b64 v) : number s = ok v := by
  obtain ⟨a, run, is⟩ := from_slice (n := 8#usize) s (by rw [h, l64]; rfl)
  unfold number
  simp only [core.convert.TryInto.Blanket.try_into, Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError, run,
    core.result.Result.unwrap, bind_ok, bind_tc_ok, from64 a v (is.trans h)]

/-- A range of a slice, by either of the two ways to take it. -/
theorem cut (s : Slice Std.U8) (j k : Std.Usize) (order : j.val ≤ k.val) (room : k.val ≤ s.val.length) :
    ∃ t : Slice Std.U8, core.slice.index.SliceIndexRangeUsizeSlice.index {start := j, «end» := k} s = ok t ∧
      core.slice.index.SliceIndexRangeUsizeSlice.get {start := j, «end» := k} s = ok (some t) ∧
      t.val = (s.val.drop j.val).take (k.val - j.val) := by
  have fits : j ≤ k ∧ k.val ≤ s.length := ⟨order, room⟩
  refine ⟨.from (s.val.slice j.val k.val) (by scalar_tac), ?_, ?_, by simp [List.slice]⟩
  · simp only [core.slice.index.SliceIndexRangeUsizeSlice.index, fits, and_self, ite_true]
  · simp only [core.slice.index.SliceIndexRangeUsizeSlice.get, fits, and_self, ite_true]

theorem read32 (s : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ s.val.length)
    (h : (s.val.drop k.val).take 4 = b32 v) :
    bald_binary_read.endian.ByteOrder.get_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError s k = ok v := by
  have cap := s.property
  obtain ⟨e, add, wadd, is⟩ := Straight.plusSize k 4#usize (by change k.val + 4 ≤ _; omega)
  have is : e.val = k.val + 4 := is
  obtain ⟨t, take, -, vt⟩ := cut s k e (by omega) (by omega)
  have vt : t.val = b32 v := by rw [vt, ← h, is, Nat.add_sub_cancel_left]
  obtain ⟨a, run, ia⟩ := from_slice (n := 4#usize) t (by rw [vt, l32]; rfl)
  have little : bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN false = .Little := by
    simp [bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN]
  simp only [bald_binary_read.endian.ByteOrder.get_at.default, bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder,
    little, bind_ok, bind_tc_ok, lift, U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE, add, wadd,
    core.slice.index.Slice.index, take, core.convert.TryInto.Blanket.try_into,
    Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError, run,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes, from32 a v (ia.trans vt)]

theorem site_exact (r : Row) (s : Site) (plain : Plain s) (h : r.val = layout s) : View.site r = ok s := by
  have whole : (Array.to_slice r).val = layout s := by simp [Array.to_slice, h]
  have size : (Array.to_slice r).val.length = 24 := by rw [whole, layout_length]
  have a := read32 (Array.to_slice r) 0#usize s.section (by rw [size]; decide) (by
    rw [whole]; exact List.take_left' (l32 _))
  have b := read32 (Array.to_slice r) 4#usize s.ordinal (by rw [size]; decide) (by
    rw [whole, layout]; change (List.drop 4 _).take 4 = _
    rw [List.drop_left' (l32 _)]; exact List.take_left' (l32 _))
  obtain ⟨t, take, -, vt⟩ := cut (Array.to_slice r) 8#usize 16#usize (by decide) (by rw [size]; decide)
  have c := number_exact t s.address (by
    rw [vt, whole, layout, ← List.append_assoc (b32 _)]
    change (List.drop 8 _).take 8 = _
    rw [List.drop_left' (by simp [l32])]; exact List.take_left' (l64 _))
  obtain ⟨u, rest, vu⟩ : ∃ u : Slice Std.U8, core.slice.index.SliceIndexRangeFromUsizeSlice.index {start := 16#usize}
      (Array.to_slice r) = ok u ∧ u.val = (layout s).drop 16 := by
    have room : (16#usize : Std.Usize).val ≤ (Array.to_slice r).length := by
      change 16 ≤ (Array.to_slice r).val.length; omega
    refine ⟨(Array.to_slice r).drop 16#usize, ?_, by simp [Slice.drop, whole]⟩
    simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index, room, ite_true]
  have d := number_exact u (s.row.getD core.num.U64.MAX) (by
    rw [vu, layout, ← List.append_assoc, ← List.append_assoc, List.drop_left' (by simp [l32, l64])])
  unfold View.site
  simp only [lift, bind_ok, bind_tc_ok, a, b, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    take, c, rest, d]
  obtain ⟨sec, ord, addr, off⟩ := s
  cases off with
  | none => simp [core.bool.Bool.then]
  | some o =>
    have : o ≠ core.num.U64.MAX := by simpa [Plain] using plain
    have again : number u = ok o := d
    simp [core.bool.Bool.then, this, View.site.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once, core.array.Array.index,
      core.ops.index.IndexSlice, core.slice.index.Slice.index, rest, again]

/-- A copy into a range of an array. -/
theorem copied (x y : Slice Std.U8) (same : y.val.length = x.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 y x = ok x := by
  obtain ⟨c, copy, rfl⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 y x same)
  exact copy

/-- What an array becomes when a range of it, opened as a slice, gets new bytes. -/
theorem opened {I : Type} (inst : core.ops.index.IndexMut (Slice Std.U8) I (Slice Std.U8)) (r : Row) (i : I) (k w : Nat)
    (room : k + w ≤ 24)
    (cut : ∃ y back, inst.index_mut (Array.to_slice r) i = ok (y, back) ∧ y.val.length = w ∧
      ∀ x : Slice Std.U8, x.val.length = w → (back x).val = r.val.setSlice! k x.val) :
    ∃ y back, core.array.Array.index_mut inst r i = ok (y, back) ∧
      (∀ x : Slice Std.U8, x.val.length = w → core.slice.Slice.copy_from_slice core.marker.CopyU8 y x = ok x) ∧
      ∀ x : Slice Std.U8, x.val.length = w → (back x).val = r.val.take k ++ (x.val ++ r.val.drop (k + w)) := by
  obtain ⟨y, back, run, len, put⟩ := cut
  have size : r.val.length = 24 := r.property
  refine ⟨y, fun o => Array.from_slice r (back o), ?_, fun x h => copied x y (len.trans h.symm), ?_⟩
  · simp only [core.array.Array.index_mut, run, bind_ok, bind_tc_ok, uncurry]
  · intro x h
    dsimp only
    rw [Array.from_slice_val _ _ (by rw [put x h, List.length_setSlice!, size]; rfl), put x h]
    have fits : min x.val.length (r.val.length - k) = w := by omega
    simp only [List.setSlice!, fits]
    rw [List.take_of_length_le (l := x.val) (by omega), List.append_assoc]

theorem record_exact (a b : Std.U32) (c d : Std.U64) :
    ∃ r : Row, record a b c d = ok r ∧ r.val = b32 a ++ (b32 b ++ (b64 c ++ b64 d)) := by
  have size : ∀ r : Row, (Array.to_slice r).length = 24 := fun r => by
    change (Array.to_slice r).val.length = 24; simp [Array.to_slice]
  have same : ∀ r : Row, (Array.to_slice r).val = r.val := fun r => by simp [Array.to_slice]
  have s32 : ∀ v : Std.U32, (Array.to_slice (core.num.U32.to_le_bytes v)).val = b32 v := fun v => by simp [Array.to_slice, b32]
  have s64 : ∀ v : Std.U64, (Array.to_slice (core.num.U64.to_le_bytes v)).val = b64 v := fun v => by simp [Array.to_slice, b64]
  have mid : ∀ (r : Row) (j k : Std.Usize), j.val ≤ k.val → k.val ≤ 24 → ∃ y back,
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)).index_mut (Array.to_slice r)
        {start := j, «end» := k} = ok (y, back) ∧ y.val.length = k.val - j.val ∧
      ∀ x : Slice Std.U8, x.val.length = k.val - j.val → (back x).val = r.val.setSlice! j.val x.val := by
    intro r j k order room
    obtain ⟨⟨y, back⟩, run, _, len, put⟩ := Straight.result
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨j, k⟩ (Array.to_slice r) order (by rw [size]; exact room))
    exact ⟨y, back, run, len, fun x _ => by rw [put, Slice.setSlice!_val, same]⟩
  let zero : Row := Array.repeat 24#usize 0#u8
  obtain ⟨y1, k1, o1, c1, p1⟩ := opened (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
    zero {«end» := 4#usize} 0 4 (by decide) (by
      obtain ⟨⟨y, back⟩, run, _, len, put⟩ := Straight.result
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨4#usize⟩ (Array.to_slice zero) (by
          change 4 ≤ _; rw [size]; decide))
      exact ⟨y, back, run, len, fun x _ => by rw [put, same]⟩)
  have q1 := p1 _ (by rw [s32 a, l32])
  obtain ⟨y2, k2, o2, c2, p2⟩ := opened (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8))
    (k1 (Array.to_slice (core.num.U32.to_le_bytes a))) {start := 4#usize, «end» := 8#usize} 4 4 (by decide)
    (mid _ 4#usize 8#usize (by decide) (by decide))
  have q2 := p2 _ (by rw [s32 b, l32])
  obtain ⟨y3, k3, o3, c3, p3⟩ := opened (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8))
    (k2 (Array.to_slice (core.num.U32.to_le_bytes b))) {start := 8#usize, «end» := 16#usize} 8 8 (by decide)
    (mid _ 8#usize 16#usize (by decide) (by decide))
  have q3 := p3 _ (by rw [s64 c, l64])
  obtain ⟨y4, k4, o4, c4, p4⟩ := opened (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8))
    (k3 (Array.to_slice (core.num.U64.to_le_bytes c))) {start := 16#usize} 16 8 (by decide) (by
      obtain ⟨⟨y, back⟩, run, _, len, put⟩ := Straight.result
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨16#usize⟩
          (Array.to_slice (k3 (Array.to_slice (core.num.U64.to_le_bytes c)))) (by change 16 ≤ _; rw [size]; decide))
      exact ⟨y, back, run, by rw [size] at len; exact len, fun x _ => by rw [put, same]; rfl⟩)
  have q4 := p4 _ (by rw [s64 d, l64])
  refine ⟨_, ?_, q4.trans ?_⟩
  · unfold record
    simp only [lift, bind_ok, bind_tc_ok, uncurry, o1, o2, o3, o4, c1 _ (by rw [s32 a, l32]), c2 _ (by rw [s32 b, l32]),
      c3 _ (by rw [s64 c, l64]), c4 _ (by rw [s64 d, l64]), zero]
  · rw [q3, q2, q1, s32, s32, s64, s64]
    have z : zero.val = List.replicate 24 0#u8 := by simp [zero, Array.repeat]
    have t : ∀ (l : Bytes) (n : Nat), l.length ≤ n → l.take n = l := fun l n h => List.take_of_length_le h
    simp [z, List.take_append, List.drop_append, l32, l64, t (b32 a) 8 (by rw [l32]; omega),
      t (b32 a) 16 (by rw [l32]; omega), t (b32 b) 12 (by rw [l32]; omega)]

end Loader
