import RelrWriter

open Aeneas Aeneas.Std Result ControlFlow relr_writer

namespace Relr.Extracted

private abbrev target := SliceU8.Insts.Relr_writerRelrTarget
private abbrev reader := relr_writer.section.closure.Insts.CoreOpsFunctionFnTupleUsizeU64

/-- The little-endian prefix of the current word, or a padding entry. -/
def slotBytes (t : RelrSlots) (data : Slice Std.U64) (i : Nat) : List Std.U8 :=
  let word := if i < t.count.val then data.val[i]! else 1#u64
  (word.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)).take t.size.val

private theorem emitBytes (t : RelrSlots) (data : Slice Std.U64)
    (i : Std.Usize) (dst : Slice Std.U8) (size : t.size.val ≤ 8)
    (count : t.count.val ≤ data.length) (len : dst.length = t.size.val) :
    t.emit (core.ops.function.FnOnceShared reader) dst i data ⦃ bytes =>
      bytes.length = t.size.val ∧ bytes.val = slotBytes t data i.val ⦄ := by
  unfold slotBytes
  simp only [RelrSlots.emit, core.ops.function.FnOnceShared.call_once,
    relr_writer.section.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
  split <;> step*
  · have bound : i.val < data.val.length := by scalar_tac
    simp [show i.val < t.count.val by scalar_tac, bytes_post, size, s_post, a_post,
      word1_post, List.getElem?_eq_getElem bound, List.slice]
  · simp [show ¬ i.val < t.count.val by scalar_tac, bytes_post, size, s_post, a_post, List.slice]

-- Checked arithmetic and wrapping arithmetic use different branches below.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem slotRange (t : RelrSlots) (i : Std.Usize)
    (bound : t.offset.val + i.val * t.size.val + t.size.val < UScalar.size .Usize) :
    t.range i ⦃ r => r.start.val = t.offset.val + i.val * t.size.val ∧
      r.end.val = t.offset.val + i.val * t.size.val + t.size.val ⦄ := by
  unfold RelrSlots.range
  rw [UScalar.size_def] at bound
  step*
  first
  | scalar_tac
  | subst_vars
    simp only [Std.Usize.wrapping_add_val_eq, Std.Usize.wrapping_mul_val_eq, UScalar.size_def]
    have mul : i.val * t.size.val < 2 ^ UScalarTy.Usize.numBits := by omega
    have add : t.offset.val + i.val * t.size.val < 2 ^ UScalarTy.Usize.numBits := by omega
    simp only [Nat.mod_eq_of_lt mul, Nat.mod_eq_of_lt add, Nat.mod_eq_of_lt bound, and_self]

/-- Each successful iteration puts the emitted bytes back into the original
buffer, then carries that buffer to the next iteration. -/
theorem writeStep (t : RelrSlots) (data : Slice Std.U64) (out : Slice Std.U8)
    (i : Std.Usize) (lt : i < t.slots)
    (room : t.offset.val + t.slots.val * t.size.val ≤ out.length)
    (size : t.size.val ≤ 8)
    (count : t.count.val ≤ data.length) :
    RelrSlots.write_loop.body target reader t.offset t.size t.count t.slots data t.slots out i
      ⦃ x => ∃ bytes : Slice Std.U8, bytes.length = t.size.val ∧ bytes.val = slotBytes t data i.val ∧
        x = cont (out.setSlice! (t.offset.val + i.val * t.size.val) bytes.val,
          Std.Usize.wrapping_add i 1#usize) ⦄ := by
  have inc : (i + 1#usize : Result Std.Usize) = ok (Std.Usize.wrapping_add i 1#usize) := by
    have h : i.val + 1 < UScalar.size .Usize :=
      Nat.lt_of_le_of_lt (Nat.succ_le_of_lt lt) (UScalar.hSize t.slots)
    change UScalar.tryMk .Usize (i.val + (1#usize).val) = _
    have good : UScalar.check_bounds .Usize (i.val + (1#usize).val) := by
      apply (UScalar.check_bounds_eq_inBounds _ _).mpr
      rw [show (1#usize).val = 1 by simp]
      rw [UScalar.size_def] at h
      exact h
    unfold UScalar.tryMk UScalar.tryMkOpt
    rw [dite_eq_left good]
    change ok _ = _
    congr 1
    apply UScalar.eq_of_val_eq
    rw [UScalar.ofNatCore_val_eq, Std.Usize.wrapping_add_val_eq,
      show (1#usize).val = 1 by simp, Nat.mod_eq_of_lt h]
  have pureInc : lift (Std.Usize.wrapping_add i 1#usize) = ok (Std.Usize.wrapping_add i 1#usize) := rfl
  unfold RelrSlots.write_loop.body
  have pos := Nat.mul_le_mul_right t.size.val (show i.val + 1 ≤ t.slots.val from lt)
  rw [Nat.succ_mul] at pos
  have bound : t.offset.val + i.val * t.size.val + t.size.val < UScalar.size .Usize := by
    rw [UScalar.size_def]
    scalar_tac
  simp [*]
  apply WP.spec_bind (slotRange t i bound)
  rintro r ⟨start, finish⟩
  have lo : r.start ≤ r.end := by scalar_tac
  have hi : r.end ≤ out.length := by scalar_tac
  have width : r.end.val - r.start.val = t.size.val := by omega
  apply WP.spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec r out lo hi)
  rintro ⟨part, back⟩ ⟨_, len, put⟩
  apply WP.spec_bind (emitBytes t data i part size count (len.trans width))
  rintro bytes ⟨n, bs⟩
  apply (WP.spec_ok _).mpr
  exact ⟨bytes, n, bs, by rw [put, start]⟩

#print axioms writeStep

/-- Write consecutive words into the reservation, leaving other bytes alone. -/
def writeBytes (t : RelrSlots) (data : Slice Std.U64) (i : Nat) (out : List Std.U8) :
    Nat → List Std.U8
  | 0 => out
  | n + 1 => writeBytes t data (i + 1)
      (out.setSlice! (t.offset.val + i * t.size.val) (slotBytes t data i)) n

private theorem writeLoop (t : RelrSlots) (data : Slice Std.U64) (out : Slice Std.U8)
    (i : Std.Usize) (n : Nat) (left : i.val + n = t.slots.val)
    (room : t.offset.val + t.slots.val * t.size.val ≤ out.length)
    (size : t.size.val ≤ 8) (count : t.count.val ≤ data.length) :
    RelrSlots.write_loop target reader t.offset t.size t.count t.slots out data t.slots i
      ⦃ file => file.val = writeBytes t data i.val out.val n ⦄ := by
  unfold RelrSlots.write_loop
  rw [loop.eq_1]
  cases n with
  | zero =>
    have stop : ¬ i < t.slots := by scalar_tac
    simp [RelrSlots.write_loop.body, stop, writeBytes]
  | succ n =>
    have lt : i < t.slots := by scalar_tac
    apply WP.spec_bind (writeStep t data out i lt room size count)
    rintro _ ⟨bytes, _, bs, rfl⟩
    have inc : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have bound := UScalar.hSize t.slots
      rw [Std.Usize.wrapping_add_val_eq, show (1#usize).val = 1 by simp, Nat.mod_eq_of_lt (by omega)]
    let out' := out.setSlice! (t.offset.val + i.val * t.size.val) bytes.val
    have next := writeLoop t data out' (Std.Usize.wrapping_add i 1#usize) n
      (by omega) (by simpa [out'] using room) size count
    simpa [RelrSlots.write_loop, inc, out', bs, writeBytes] using next
termination_by n

theorem writeAll (t : RelrSlots) (data : Slice Std.U64) (out : Slice Std.U8)
    (room : t.offset.val + t.slots.val * t.size.val ≤ out.length)
    (size : t.size.val ≤ 8) (count : t.count.val ≤ data.length) :
    t.write target reader out data ⦃ file => file.val = writeBytes t data 0 out.val t.slots.val ⦄ := by
  exact writeLoop t data out 0#usize t.slots.val (by simp) room size count

#print axioms writeAll

def Fits (offset bytes : Std.U64) (width count limit : Std.Usize) : Prop :=
  bytes.val % width.val = 0 ∧ count.val ≤ bytes.val / width.val ∧
  offset.val + bytes.val ≤ limit.val

/-- Both integer conversions, divisibility, capacity and end-of-file checks. -/
theorem admission (offset bytes : Std.U64) (width count limit : Std.Usize)
    (pos : width.val ≠ 0) :
    RelrSlots.checked offset bytes width count limit ⦃ plan =>
      match plan with
      | none => ¬ Fits offset bytes width count limit
      | some t => Fits offset bytes width count limit ∧
        t.offset.val = offset.val ∧ t.size = width ∧ t.count = count ∧
        t.slots.val = bytes.val / width.val ⦄ := by
  have max : limit.val ≤ Std.Usize.max := by scalar_tac
  unfold RelrSlots.checked relr_writer.Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from Fits
  apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec offset)
  rintro r ⟨good, bad⟩
  by_cases off : offset.val ≤ Std.Usize.max
  case neg =>
    rw [bad (by omega)]
    simp [core.result.Result.ok]
    omega
  obtain ⟨o, rfl, ho⟩ := good off
  simp only [core.result.Result.ok, core.option.Try.branch, bind_ok]
  apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec bytes)
  rintro r ⟨okLen, badLen⟩
  by_cases len : bytes.val ≤ Std.Usize.max
  case neg =>
    rw [badLen (by omega)]
    simp
    omega
  obtain ⟨n, rfl, hn⟩ := okLen len
  simp only [bind_ok]
  apply WP.spec_bind (Std.Usize.div_spec n pos)
  intro slots hs
  have endOk := Std.Usize.checked_add_bv_spec o n
  cases e : Std.Usize.checked_add o n with
  | none =>
    rw [e] at endOk
    simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, lift, hn, hs]
    change Std.Usize.max < o.val + n.val at endOk
    omega
  | some stop =>
    rw [e] at endOk
    simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, lift, hn, hs]
    split_ifs <;> simp_all

#print axioms admission

/-- A layout with one file-backed section for checking the composition. -/
def oneSection (offset bytes size : Std.U64) : Layout :=
  ⟨Slice.from [⟨offset, bytes, false⟩] (by scalar_tac), size⟩

def emitSection (file : Slice Std.U8) (offset bytes size : Std.U64) (data : Slice Std.U64) := do
  let (res, out) ← relr_writer.section file (oneSection offset bytes size) ⟨some 0#usize⟩ (some data)
  ok ((match res with | .Ok () => some () | .Err _ => none), out)

private def file : Slice Std.U8 := Slice.from (List.replicate 10 255#u8) (by scalar_tac)
private def data : Slice Std.U64 := Slice.from [0x04030201#u64] (by scalar_tac)

#guard (emitSection file 1#u64 8#u64 4#u64 data).reducesTo
  (some (), Slice.from [255#u8, 1#u8, 2#u8, 3#u8, 4#u8, 1#u8, 0#u8, 0#u8, 0#u8, 255#u8] (by scalar_tac))
#guard (emitSection file 1#u64 8#u64 8#u64 data).reducesTo
  (some (), Slice.from [255#u8, 1#u8, 2#u8, 3#u8, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 255#u8] (by scalar_tac))
#guard (emitSection file 3#u64 8#u64 4#u64 data).reducesTo (none, file)

end Relr.Extracted
