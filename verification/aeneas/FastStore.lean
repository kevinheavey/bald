import PeFastReloc
import PeLinkRelocProofs
import PeStore
import PeParts

/-! Reading and writing whole numbers in the fields of a section. -/
open Aeneas Aeneas.Std Result
open PeBytes (raw)
open PeStore (part store)
open PeLink.Tables (leBytes)
open bald_pe_fast_reloc bald_pe_fast_reloc.bald_binary_read.endian
namespace FastStore
set_option linter.unusedSimpArgs false

/-- The number that a field holds. -/
def word (file : List Std.U8) (k n : Nat) : Nat := Stub.unsigned (part file k n)

theorem unsigned_lt (l : List Std.U8) : Stub.unsigned l < 2^(8*l.length) := by
  induction l with
  | nil => simp [Stub.unsigned]
  | cons b r ih =>
    have : b.val < 256 := b.hmax
    simp only [Stub.unsigned,List.length_cons,Nat.mul_add,Nat.pow_add]
    omega

/-- Bytes from `k` to `k+w`, if the buffer has them. -/
private theorem cut (file : Slice Std.U8) (k w : Std.Usize) :
    if k.val+w.val ≤ file.val.length then
      ∃ e s, Std.Usize.checked_add k w = some e ∧
        core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file {start := k, «end» := e} = ok (some s) ∧
        s.val = part file.val k.val w.val
    else Std.Usize.checked_add k w = none ∨ ∃ e, Std.Usize.checked_add k w = some e ∧
        core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file {start := k, «end» := e} = ok none := by
  have spec := Std.Usize.checked_add_bv_spec k w
  have cap : file.val.length ≤ Std.Usize.max := file.property
  cases h : Std.Usize.checked_add k w with
  | none =>
    rw [h] at spec
    rw [ite_eq_right (by simp only at spec; omega)]; exact .inl rfl
  | some e =>
    rw [h] at spec
    have is : e.val = k.val+w.val := spec.2.1
    split_ifs with room
    · refine ⟨e,.from (file.val.slice k.val e.val) (by scalar_tac),rfl,?_,?_⟩
      · simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
        rw [ite_eq_left ⟨by scalar_tac,by simp only [Slice.length]; scalar_tac⟩]
      · simp [part,List.slice,is]
    · refine .inr ⟨e,rfl,?_⟩
      simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
      rw [ite_eq_right (by simp only [Slice.length]; scalar_tac)]

private theorem array {n : Std.Usize} (s : Slice Std.U8) (h : s.val.length = n.val) :
    ∃ a : Std.Array Std.U8 n, core.convert.TryInto.Blanket.try_into
      (Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError n core.marker.CopyU8) s = ok (.Ok a) ∧ a.val = s.val := by
  refine ⟨.from s.val (by simp [h]),?_,by simp⟩
  simp only [core.convert.TryInto.Blanket.try_into]
  simp [core.array.TryFromArrayCopySlice.try_from,Slice.length,h]

/-- A 32-bit signed number, if the buffer has it. -/
theorem read32 (file : Slice Std.U8) (k : Std.Usize) :
    if k.val+4 ≤ file.val.length then
      ∃ v, Endian.read I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError .Little file k = ok (some v) ∧
        v.val = PeLink.Reloc.extend 32 (word file.val k.val 4)
    else Endian.read I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError .Little file k = ok none := by
  have h := cut file k 4#usize
  simp only [show (4#usize).val = 4 from rfl] at h
  split_ifs at h ⊢ with room
  · obtain ⟨e,s,add,get,is⟩ := h
    obtain ⟨a,arr,same⟩ := array (n := 4#usize) s (by rw [is,PeStore.field_length room]; rfl)
    refine ⟨core.num.I32.from_le_bytes a,?_,?_⟩
    · simp only [Endian.read,lift,bind_ok,add,core.option.Try.branch,get,arr,core.result.Result.ok,
        I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
        I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes]
    · have small := unsigned_lt (part file.val k.val 4)
      rw [PeStore.field_length room] at small
      rw [Stub.offset32,same,is]
      simp only [Stub.signed,PeLink.Reloc.extend,word]
      split_ifs <;> omega
  · rcases h with add | ⟨e,add,get⟩ <;>
      simp only [Endian.read,lift,bind_ok,add,core.option.Try.branch,
        I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,core.option.FromResidual.from_residual]
    simp only [get,bind_ok]

/-- A 64-bit number, if the buffer has it. -/
theorem read64 (file : Slice Std.U8) (k : Std.Usize) :
    if k.val+8 ≤ file.val.length then
      ∃ v, Endian.read U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError .Little file k = ok (some v) ∧
        v.val = word file.val k.val 8
    else Endian.read U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError .Little file k = ok none := by
  have h := cut file k 8#usize
  simp only [show (8#usize).val = 8 from rfl] at h
  split_ifs at h ⊢ with room
  · obtain ⟨e,s,add,get,is⟩ := h
    obtain ⟨a,arr,same⟩ := array (n := 8#usize) s (by rw [is,PeStore.field_length room]; rfl)
    refine ⟨core.num.U64.from_le_bytes a,?_,by rw [Stub.word64,same,is]; rfl⟩
    simp only [Endian.read,lift,bind_ok,add,core.option.Try.branch,get,arr,core.result.Result.ok,
        U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.SIZE,
        U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.from_bytes]
  · rcases h with add | ⟨e,add,get⟩ <;>
      simp only [Endian.read,lift,bind_ok,add,core.option.Try.branch,
        U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.SIZE,core.option.FromResidual.from_residual]
    simp only [get,bind_ok]

/-- An unsigned 32-bit number, if the buffer has it. -/
theorem read_word (file : Slice Std.U8) (k : Std.Usize) :
    if k.val+4 ≤ file.val.length then
      ∃ v, Endian.read U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError .Little file k = ok (some v) ∧
        v.val = word file.val k.val 4
    else Endian.read U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError .Little file k = ok none := by
  have h := cut file k 4#usize
  simp only [show (4#usize).val = 4 from rfl] at h
  split_ifs at h ⊢ with room
  · obtain ⟨e,s,add,get,is⟩ := h
    obtain ⟨a,arr,same⟩ := array (n := 4#usize) s (by rw [is,PeStore.field_length room]; rfl)
    refine ⟨core.num.U32.from_le_bytes a,?_,by rw [Stub.word32,same,is]; rfl⟩
    simp only [Endian.read,lift,bind_ok,add,core.option.Try.branch,get,arr,core.result.Result.ok,
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes]
  · rcases h with add | ⟨e,add,get⟩ <;>
      simp only [Endian.read,lift,bind_ok,add,core.option.Try.branch,
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,core.option.FromResidual.from_residual]
    simp only [get,bind_ok]

/-- A 16-bit number that the buffer has. -/
theorem get16 (file : Slice Std.U8) (k : Std.Usize) (room : k.val+2 ≤ file.val.length) :
    ∃ v, ByteOrder.get_at.default (Order.Insts.Bald_binary_readEndianByteOrder false)
        U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError file k = ok v ∧ v.val = word file.val k.val 2 := by
  obtain ⟨e,add,wadd,is⟩ := PeStore.after file k 2#usize room
  obtain ⟨s,mid,at_⟩ := Stub.middle file k e (by rw [is]; omega) (by rw [is]; exact room)
  have at_ : s.val = part file.val k.val 2 := by rw [at_,is]; simp [part]
  obtain ⟨a,arr,same⟩ := array (n := 2#usize) s (by rw [at_,PeStore.field_length room]; rfl)
  refine ⟨core.num.U16.from_le_bytes a,?_,?_⟩
  · simp only [ByteOrder.get_at.default,U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,add,wadd,lift,bind_ok,
      core.slice.index.Slice.index,mid,arr,Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
      U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.from_bytes]
  · change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 16).toNat = _
    have cast {m n : Nat} (h : m = n) (x : BitVec m) : (x.cast h).toNat = x.toNat := by subst n; rfl
    rw [cast,Stub.little,same,at_]; rfl

private theorem as_slice {n : Std.Usize} (a : Array Std.U8 n) :
    Array.Insts.CoreConvertAsRefSlice.as_ref a = ok a.to_slice := rfl

theorem put16 (file : Slice Std.U8) (k : Std.Usize) (v : Std.U16) (room : k.val+2 ≤ file.val.length) :
    ∃ r, ByteOrder.put_at.default (Order.Insts.Bald_binary_readEndianByteOrder false)
        U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) file k v = ok r ∧
      raw r.val = store (raw file.val) k.val (leBytes 2 v.val) := by
  obtain ⟨e,add,wadd,is⟩ := PeStore.after file k 2#usize room
  have len : (core.num.U16.to_le_bytes v).to_slice.val.length = 2 := by simp [Array.to_slice]
  obtain ⟨a,back,r,cut,copy,put,are⟩ := PeStore.copy file (core.num.U16.to_le_bytes v).to_slice k e
    (by rw [len]; exact is) (by rw [len]; exact room)
  rw [PeBytes.whole,PeBytes.raw16] at are
  refine ⟨r,?_,are⟩
  simp only [ByteOrder.put_at.default,U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,
    Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.to_bytes,
    Array.Insts.CoreConvertAsRefSlice,as_slice,add,wadd,lift,bind_ok]
  simp only [core.ops.index.IndexMutSlice,cut,bind_ok,uncurry_apply_pair,copy,put]

theorem put32 (file : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val+4 ≤ file.val.length) :
    ∃ r, ByteOrder.put_at.default (Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) file k v = ok r ∧
      raw r.val = store (raw file.val) k.val (leBytes 4 v.val) := by
  obtain ⟨e,add,wadd,is⟩ := PeStore.after file k 4#usize room
  have len : (core.num.U32.to_le_bytes v).to_slice.val.length = 4 := by simp [Array.to_slice]
  obtain ⟨a,back,r,cut,copy,put,are⟩ := PeStore.copy file (core.num.U32.to_le_bytes v).to_slice k e
    (by rw [len]; exact is) (by rw [len]; exact room)
  rw [PeBytes.whole,PeBytes.raw32] at are
  refine ⟨r,?_,are⟩
  simp only [ByteOrder.put_at.default,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
    Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
    Array.Insts.CoreConvertAsRefSlice,as_slice,add,wadd,lift,bind_ok]
  simp only [core.ops.index.IndexMutSlice,cut,bind_ok,uncurry_apply_pair,copy,put]

/-- A signed number is stored in two's complement. -/
theorem put_signed (file : Slice Std.U8) (k : Std.Usize) (v : Std.I32) (room : k.val+4 ≤ file.val.length) :
    ∃ r, ByteOrder.put_at.default (Order.Insts.Bald_binary_readEndianByteOrder false)
        I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) file k v = ok r ∧
      raw r.val = store (raw file.val) k.val (leBytes 4 (PeLink.Reloc.low 32 v.val)) := by
  obtain ⟨e,add,wadd,is⟩ := PeStore.after file k 4#usize room
  have len : (core.num.I32.to_le_bytes v).to_slice.val.length = 4 := by simp [Array.to_slice]
  obtain ⟨a,back,r,cut,copy,put,are⟩ := PeStore.copy file (core.num.I32.to_le_bytes v).to_slice k e
    (by rw [len]; exact is) (by rw [len]; exact room)
  have bytes : raw (core.num.I32.to_le_bytes v).val = leBytes 4 (PeLink.Reloc.low 32 v.val) := by
    have := PeBytes.raw32 ⟨v.bv⟩
    rw [show (⟨v.bv⟩ : Std.U32).val = PeLink.Reloc.low 32 v.val by
      show v.bv.toNat = ((v.bv.toInt)%((2^32 : Nat) : Int)).toNat
      rw [BitVec.toInt_eq_toNat_bmod,Int.bmod_emod]
      have := v.bv.isLt
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast this)]; rfl] at this
    exact this
  rw [PeBytes.whole,bytes] at are
  refine ⟨r,?_,are⟩
  simp only [ByteOrder.put_at.default,I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
    Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
    Array.Insts.CoreConvertAsRefSlice,as_slice,add,wadd,lift,bind_ok]
  simp only [core.ops.index.IndexMutSlice,cut,bind_ok,uncurry_apply_pair,copy,put]

theorem put64 (file : Slice Std.U8) (k : Std.Usize) (v : Std.U64) (room : k.val+8 ≤ file.val.length) :
    ∃ r, ByteOrder.put_at.default (Order.Insts.Bald_binary_readEndianByteOrder false)
        U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) file k v = ok r ∧
      raw r.val = store (raw file.val) k.val (leBytes 8 v.val) := by
  obtain ⟨e,add,wadd,is⟩ := PeStore.after file k 8#usize room
  have len : (core.num.U64.to_le_bytes v).to_slice.val.length = 8 := by simp [Array.to_slice]
  obtain ⟨a,back,r,cut,copy,put,are⟩ := PeStore.copy file (core.num.U64.to_le_bytes v).to_slice k e
    (by rw [len]; exact is) (by rw [len]; exact room)
  rw [PeBytes.whole,PeBytes.raw64] at are
  refine ⟨r,?_,are⟩
  simp only [ByteOrder.put_at.default,U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.SIZE,
    Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.to_bytes,
    Array.Insts.CoreConvertAsRefSlice,as_slice,add,wadd,lift,bind_ok]
  simp only [core.ops.index.IndexMutSlice,cut,bind_ok,uncurry_apply_pair,copy,put]

end FastStore
