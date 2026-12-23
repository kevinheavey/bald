import PeExport
import PeParts

/-! The checks of an export table on numbers, and its writes on bytes. -/
open Aeneas Aeneas.Std Result bald_pe_export
open PeBytes (raw)
open PeStore (store)
open PeParts
namespace ExportStore
set_option linter.unusedSimpArgs false

theorem range_ok (x : Std.U64) (w size : Std.Usize) (field : Str) :
    ∃ r, range x w size field = ok r ∧
      match r with
      | .Ok v => v.val = x.val ∧ x.val+w.val ≤ size.val
      | .Err _ => size.val < x.val+w.val := by
  obtain ⟨r,run,post⟩ := usize_of x size
  unfold range
  simp only [run,bind_ok,lift]
  cases r with
  | Err e => exact ⟨_,rfl,by simp only at post ⊢; omega⟩
  | Ok v =>
    simp only at post
    have sum := Std.Usize.checked_add_bv_spec v w
    cases h : Std.Usize.checked_add v w with
    | none =>
      rw [h] at sum
      replace sum : Std.Usize.max < v.val+w.val := sum
      have : size.val ≤ Std.Usize.max := by scalar_tac
      exact ⟨_,by simp only [h]; rfl,by simp only; omega⟩
    | some e =>
      rw [h] at sum
      have is : e.val = v.val+w.val := sum.2.1
      by_cases past : e > size
      · have : size.val < e.val := past
        exact ⟨_,by simp only [h,past,ite_true]; rfl,by simp only; omega⟩
      · have : ¬ size.val < e.val := past
        exact ⟨_,by simp only [h,past,ite_false]; rfl,by simp only; omega⟩

theorem rows_ok (x : Std.U64) (n w size : Std.Usize) (field : Str) :
    ∃ r, rows x n w size field = ok r ∧
      match r with
      | .Ok v => v.val = x.val ∧ x.val+n.val*w.val ≤ size.val
      | .Err _ => size.val < x.val+n.val*w.val := by
  unfold rows
  have prod := Std.Usize.checked_mul_bv_spec n w
  simp only [lift,bind_ok]
  cases h : Std.Usize.checked_mul n w with
  | none =>
    rw [h] at prod
    replace prod : Std.Usize.max < n.val*w.val := prod
    have : size.val ≤ Std.Usize.max := by scalar_tac
    exact ⟨_,rfl,by simp only; omega⟩
  | some e =>
    rw [h] at prod
    obtain ⟨r,run,post⟩ := range_ok x e size field
    rw [show e.val = n.val*w.val from prod.2.1] at post
    exact ⟨r,run,post⟩

theorem rva_ok (x y : Std.U64) (field : Str) :
    ∃ r, encoded_rva x y field = ok r ∧
      match r with
      | .Ok v => v.val = x.val+y.val
      | .Err _ => 2^32 ≤ x.val+y.val := by
  unfold encoded_rva
  have sum := Std.U64.checked_add_bv_spec x y
  have := Std.U64.max_eq
  have := Std.U32.max_eq
  simp only [lift,bind_ok]
  cases h : Std.U64.checked_add x y with
  | none =>
    rw [h] at sum
    replace sum : Std.U64.max < x.val+y.val := sum
    exact ⟨_,by simp only [h]; rfl,by simp only; omega⟩
  | some z =>
    rw [h] at sum
    have is : z.val = x.val+y.val := sum.2.1
    obtain ⟨r,run,good,bad⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec z)
    simp only [h,run,bind_ok]
    rcases Nat.lt_or_ge Std.U32.max z.val with big | small
    · rw [bad big]
      exact ⟨_,rfl,by simp only; omega⟩
    · obtain ⟨v,rfl,isv⟩ := good small
      exact ⟨_,rfl,by simp only; omega⟩

private theorem as_slice {n : Std.Usize} (a : Array Std.U8 n) :
    Array.Insts.CoreConvertAsRefSlice.as_ref a = ok a.to_slice := rfl

/-- `&mut buf[..]`. -/
theorem whole_mut (buf : alloc.vec.Vec Std.U8) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice Std.U8) buf () = ok (buf.slice,fun s => ⟨s⟩) := by
  simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexRangeFullSlice.index_mut,bind_tc_ok]; rfl

/-- A number of 32 bits. -/
theorem put32 (buf : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val+4 ≤ buf.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default
        (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false) U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) buf k v = ok r ∧
      raw r.val = store (raw buf.val) k.val (PeLink.Tables.leBytes 4 v.val) ∧ r.val.length = buf.val.length := by
  obtain ⟨e,add,wadd,is⟩ := PeStore.after buf k 4#usize room
  have len : (core.num.U32.to_le_bytes v).to_slice.val.length = 4 := by simp [Array.to_slice]
  obtain ⟨a,back,r,cut,copy,put,are⟩ := PeStore.copy buf (core.num.U32.to_le_bytes v).to_slice k e
    (by rw [len]; exact is) (by rw [len]; exact room)
  rw [PeBytes.whole,PeBytes.raw32] at are
  refine ⟨r,?_,are,by rw [← PeBytes.raw_length,are,PeStore.store_length (by simpa using room),PeBytes.raw_length]⟩
  simp only [bald_binary_read.endian.ByteOrder.put_at.default,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
    Array.Insts.CoreConvertAsRefSlice,as_slice,add,wadd,lift,bind_ok]
  simp only [core.ops.index.IndexMutSlice,cut,bind_ok,uncurry_apply_pair,copy,put]

/-- A number of 16 bits. -/
theorem put16 (buf : Slice Std.U8) (k : Std.Usize) (v : Std.U16) (room : k.val+2 ≤ buf.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default
        (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false) U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) buf k v = ok r ∧
      raw r.val = store (raw buf.val) k.val (PeLink.Tables.leBytes 2 v.val) ∧ r.val.length = buf.val.length := by
  obtain ⟨e,add,wadd,is⟩ := PeStore.after buf k 2#usize room
  have len : (core.num.U16.to_le_bytes v).to_slice.val.length = 2 := by simp [Array.to_slice]
  obtain ⟨a,back,r,cut,copy,put,are⟩ := PeStore.copy buf (core.num.U16.to_le_bytes v).to_slice k e
    (by rw [len]; exact is) (by rw [len]; exact room)
  rw [PeBytes.whole,PeBytes.raw16] at are
  refine ⟨r,?_,are,by rw [← PeBytes.raw_length,are,PeStore.store_length (by simpa using room),PeBytes.raw_length]⟩
  simp only [bald_binary_read.endian.ByteOrder.put_at.default,U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.to_bytes,
    Array.Insts.CoreConvertAsRefSlice,as_slice,add,wadd,lift,bind_ok]
  simp only [core.ops.index.IndexMutSlice,cut,bind_ok,uncurry_apply_pair,copy,put]

/-- A string, whose end is a zero byte that the new table already has. -/
theorem string_ok (buf : Slice Std.U8) (off : Std.U64) (text : Slice Std.U8) (field : Str) :
    ∃ r out, put_string buf off text field = ok (r,out) ∧
      match r with
      | .Ok _ => raw out.val = store (raw buf.val) off.val (raw text.val) ∧ out.val.length = buf.val.length ∧
          off.val+text.val.length+1 ≤ buf.val.length
      | .Err _ => buf.val.length < off.val+text.val.length+1 := by
  unfold put_string
  have cap : buf.val.length ≤ Std.Usize.max := buf.property
  have sum := Std.Usize.checked_add_bv_spec (Slice.len text) 1#usize
  simp only [lift,bind_ok]
  cases h : Std.Usize.checked_add (Slice.len text) 1#usize with
  | none =>
    rw [h] at sum
    replace sum : Std.Usize.max < text.val.length+1 := sum
    exact ⟨_,_,rfl,by simp only; omega⟩
  | some w =>
  rw [h] at sum
  have isw : w.val = text.val.length+1 := sum.2.1
  obtain ⟨r,run,post⟩ := range_ok off w (Slice.len buf) field
  simp only [run,bind_ok]
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,?_⟩
    change buf.val.length < _ at post
    simp only; omega
  | Ok k =>
  obtain ⟨isk,room⟩ := post
  replace room : off.val+w.val ≤ buf.val.length := room
  obtain ⟨e,add,wadd,is⟩ := PeStore.after buf k (Slice.len text) (by change k.val+text.val.length ≤ _; omega)
  obtain ⟨a,back,r,cut,copy,put,are⟩ := PeStore.copy buf text k e is (by omega)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,add,wadd,lift,cut,uncurry_apply_pair,copy,put]
  rw [isk] at are
  exact ⟨_,_,rfl,are,by
    rw [← PeBytes.raw_length,are,PeStore.store_length (by simp only [PeBytes.raw_length]; omega),PeBytes.raw_length],
    by omega⟩

end ExportStore
