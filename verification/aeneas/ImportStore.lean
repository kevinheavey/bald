import PeImport
import PeParts

/-! What each kind of write does to the bytes of an import table. -/
open Aeneas Aeneas.Std Result bald_pe_import
open PeBytes (raw)
open PeStore (store)
open PeParts
namespace ImportStore
set_option linter.unusedSimpArgs false

/-- Where a write goes, and its bytes. -/
def effect : ValidatedWrite → Nat × List UInt8
  | .Zero k n => (k.val,List.replicate n.val 0)
  | .U16 k v => (k.val,PeLink.Tables.leBytes 2 v.val)
  | .U32 k v => (k.val,PeLink.Tables.leBytes 4 v.val)
  | .U64 k v => (k.val,PeLink.Tables.leBytes 8 v.val)
  | .Bytes k s => (k.val,raw s.val)

private theorem copied (buf x : Slice Std.U8) (k n : Std.Usize) (is : n.val = k.val+x.val.length)
    (room : k.val+x.val.length ≤ buf.val.length) :
    ∃ r, (do
      let (s,back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) buf
        {start := k, «end» := n}
      let t ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s x
      ok (back t)) = ok r ∧ raw r.val = store (raw buf.val) k.val (raw x.val) := by
  obtain ⟨a,back,r,cut,copy,put,are⟩ := PeStore.copy buf x k n is room
  exact ⟨r,by simp only [cut,bind_ok,uncurry_apply_pair,copy,put],are⟩

private theorem as_slice {n : Std.Usize} (a : Array Std.U8 n) :
    Array.Insts.CoreConvertAsRefSlice.as_ref a = ok a.to_slice := rfl

theorem apply_ok (buf : Slice Std.U8) (w : ValidatedWrite)
    (room : (effect w).1+(effect w).2.length ≤ buf.val.length) :
    ∃ r, apply_validated_write buf w = ok r ∧ raw r.val = store (raw buf.val) (effect w).1 (effect w).2 := by
  cases w with
  | Zero k n =>
    simp only [effect,List.length_replicate] at room ⊢
    obtain ⟨e,add,wadd,is⟩ := PeStore.after buf k n room
    obtain ⟨a,back,z,r,cut,clear,put,are⟩ := PeStore.fill buf k e n.val is room
    exact ⟨r,by simp only [apply_validated_write,add,wadd,lift,cut,bind_ok,uncurry_apply_pair,clear,put],are⟩
  | Bytes k s =>
    simp only [effect,PeBytes.raw_length] at room ⊢
    obtain ⟨e,add,wadd,is⟩ := PeStore.after buf k (Slice.len s) (by simpa using room)
    obtain ⟨r,run,are⟩ := copied buf s k e (by simpa using is) room
    refine ⟨r,?_,are⟩
    simp only [apply_validated_write,add,wadd,lift,bind_ok]
    exact run
  | U16 k v =>
    simp only [effect,PeLink.Tables.leBytes_length] at room ⊢
    obtain ⟨e,add,wadd,is⟩ := PeStore.after buf k 2#usize room
    have len : (core.num.U16.to_le_bytes v).to_slice.val.length = 2 := by simp [Array.to_slice]
    obtain ⟨a,back,r,cut,copy,put,are⟩ := PeStore.copy buf (core.num.U16.to_le_bytes v).to_slice k e
      (by rw [len]; exact is) (by rw [len]; exact room)
    refine ⟨r,?_,by rw [are,PeBytes.whole,PeBytes.raw16]⟩
    simp only [apply_validated_write,bald_binary_read.endian.ByteOrder.put_at.default,
      U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,
      bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
      U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.to_bytes,
      Array.Insts.CoreConvertAsRefSlice,as_slice,add,wadd,lift,bind_ok]
    simp only [core.ops.index.IndexMutSlice,cut,bind_ok,uncurry_apply_pair,copy,put]
  | U32 k v =>
    simp only [effect,PeLink.Tables.leBytes_length] at room ⊢
    obtain ⟨e,add,wadd,is⟩ := PeStore.after buf k 4#usize room
    have len : (core.num.U32.to_le_bytes v).to_slice.val.length = 4 := by simp [Array.to_slice]
    obtain ⟨a,back,r,cut,copy,put,are⟩ := PeStore.copy buf (core.num.U32.to_le_bytes v).to_slice k e
      (by rw [len]; exact is) (by rw [len]; exact room)
    refine ⟨r,?_,by rw [are,PeBytes.whole,PeBytes.raw32]⟩
    simp only [apply_validated_write,bald_binary_read.endian.ByteOrder.put_at.default,
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
      bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
      Array.Insts.CoreConvertAsRefSlice,as_slice,add,wadd,lift,bind_ok]
    simp only [core.ops.index.IndexMutSlice,cut,bind_ok,uncurry_apply_pair,copy,put]
  | U64 k v =>
    simp only [effect,PeLink.Tables.leBytes_length] at room ⊢
    obtain ⟨e,add,wadd,is⟩ := PeStore.after buf k 8#usize room
    have len : (core.num.U64.to_le_bytes v).to_slice.val.length = 8 := by simp [Array.to_slice]
    obtain ⟨a,back,r,cut,copy,put,are⟩ := PeStore.copy buf (core.num.U64.to_le_bytes v).to_slice k e
      (by rw [len]; exact is) (by rw [len]; exact room)
    refine ⟨r,?_,by rw [are,PeBytes.whole,PeBytes.raw64]⟩
    simp only [apply_validated_write,bald_binary_read.endian.ByteOrder.put_at.default,
      U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.SIZE,
      bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
      U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.to_bytes,
      Array.Insts.CoreConvertAsRefSlice,as_slice,add,wadd,lift,bind_ok]
    simp only [core.ops.index.IndexMutSlice,cut,bind_ok,uncurry_apply_pair,copy,put]

/-! The checks before a write, on numbers. -/

theorem range_ok (x : Std.U64) (w planned : Std.Usize) (field : Str) :
    ∃ r, checked_range x w planned field = ok r ∧
      match r with
      | .Ok v => v.val = x.val ∧ x.val+w.val ≤ planned.val
      | .Err _ => planned.val < x.val+w.val := by
  obtain ⟨r,run,post⟩ := usize_of x planned
  unfold checked_range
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
      have : planned.val ≤ Std.Usize.max := by scalar_tac
      exact ⟨_,by simp only [h]; rfl,by simp only; omega⟩
    | some e =>
      rw [h] at sum
      have is : e.val = v.val+w.val := sum.2.1
      by_cases past : e > planned
      · have : planned.val < e.val := past
        exact ⟨_,by simp only [h,past,ite_true]; rfl,by simp only; omega⟩
      · have : ¬ planned.val < e.val := past
        exact ⟨_,by simp only [h,past,ite_false]; rfl,by simp only; omega⟩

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

theorem add_ok (x y : Std.U64) :
    ∃ r, bald_pe_import.add x y = ok r ∧
      match r with
      | .Ok v => v.val = x.val+y.val
      | .Err _ => 2^64 ≤ x.val+y.val := by
  unfold bald_pe_import.add
  have sum := Std.U64.checked_add_bv_spec x y
  have := Std.U64.max_eq
  simp only [lift,bind_ok]
  cases h : Std.U64.checked_add x y with
  | none =>
    rw [h] at sum
    replace sum : Std.U64.max < x.val+y.val := sum
    exact ⟨_,rfl,by simp only; omega⟩
  | some z =>
    rw [h] at sum
    exact ⟨_,rfl,sum.2.1⟩

theorem mul_ok (x y : Std.U64) :
    match Std.U64.checked_mul x y with
      | some v => v.val = x.val*y.val
      | none => 2^64 ≤ x.val*y.val := by
  have prod := Std.U64.checked_mul_bv_spec x y
  have := Std.U64.max_eq
  cases h : Std.U64.checked_mul x y with
  | none =>
    rw [h] at prod
    replace prod : Std.U64.max < x.val*y.val := prod
    simp only; omega
  | some z =>
    rw [h] at prod
    exact prod.2.1

theorem bytes_ok (extra : Std.U64) (n : Std.Usize) (w : Std.U64) (wide : 0 < w.val) :
    ∃ r, bytes_for extra n w = ok r ∧
      match r with
      | .Ok v => v.val = (n.val+extra.val)*w.val
      | .Err _ => 2^64 ≤ (n.val+extra.val)*w.val := by
  unfold bytes_for
  obtain ⟨r,run,post⟩ := add_ok (UScalar.cast .U64 n) extra
  simp only [lift,run,bind_ok]
  rw [widen] at post
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,rfl,?_⟩
    simp only at post ⊢
    exact Nat.le_trans post (Nat.le_mul_of_pos_right _ wide)
  | Ok v =>
    simp only at post
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    have prod := mul_ok v w
    rw [post] at prod
    cases h : Std.U64.checked_mul v w <;> rw [h] at prod <;> exact ⟨_,rfl,prod⟩

end ImportStore
