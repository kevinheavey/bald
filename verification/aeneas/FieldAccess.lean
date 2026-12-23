import LinkFields
import BinaryRead

/-! Little-endian fields of 16, 32 and 64 bits, read and written as the
reference linkers do, at any offset of any slice. -/
open Aeneas Aeneas.Std Result bald_binary_read
namespace FieldAccess
set_option linter.unusedSimpArgs false

private theorem reads {T : Type} {n : Std.Usize} (inst : endian.Int T (Array Std.U8 n) core.array.TryFromSliceError)
    (value : T → Nat) (size : inst.SIZE = ok n)
    (convert : inst.coreconvertTryFromSelf_BytesSharedSliceU8Self_Clause4_ErrorInst.try_from =
      core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8)
    (decode : ∀ a, ∃ v, inst.from_bytes a .Little = ok v ∧ value v = Stub.unsigned a.val)
    (data : Slice Std.U8) (k : Std.Usize) :
    ∃ r, endian.Endian.read inst .Little data k = ok r ∧
      r.map value = (CoreLink.field (LinkBytes.bytes data.val) k.val n.val).toOption := by
  have top : data.val.length ≤ Std.Usize.max := data.property
  have sum := Std.Usize.checked_add_bv_spec k n
  simp only [endian.Endian.read,size,lift,bind_ok]
  cases e : Std.Usize.checked_add k n with
  | none =>
    rw [e] at sum
    refine ⟨none,by simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual],?_⟩
    have : ¬ k.val + n.val ≤ data.val.length := by have : Std.Usize.max < k.val + n.val := sum; omega
    simp [CoreLink.field,this,Except.toOption]
  | some m =>
    rw [e] at sum
    have is : m.val = k.val + n.val := sum.2.1
    by_cases fits : k.val + n.val ≤ data.val.length
    · obtain ⟨s,cut,part⟩ : ∃ s, core.slice.index.SliceIndexRangeUsizeSlice.get {start := k, «end» := m} data = ok (some s) ∧
          s.val = Stub.field data.val k.val n.val := by
        have inside : k ≤ m ∧ m ≤ data.length := ⟨by scalar_tac,by change m.val ≤ data.val.length; omega⟩
        refine ⟨.from (data.val.slice k.val m.val) (by scalar_tac),?_,by simp [List.slice,Stub.field,is]⟩
        simp only [core.slice.index.SliceIndexRangeUsizeSlice.get,inside,and_self,ite_true]
      obtain ⟨a,copy,same⟩ := Stub.array (n := n) s (by rw [part,Stub.field,List.length_take,List.length_drop]; omega)
      obtain ⟨v,run,is⟩ := decode a
      refine ⟨some v,?_,?_⟩
      · simp only [core.option.Try.branch,bind_ok,core.slice.Slice.get,cut,core.convert.TryInto.Blanket.try_into,convert,copy,
          core.result.Result.ok,run]
      · rw [LinkFields.field_unsigned _ _ _ fits,Option.map_some,is,same,part]; rfl
    · refine ⟨none,?_,by simp [CoreLink.field,fits,Except.toOption]⟩
      have outside : ¬ (k ≤ m ∧ m ≤ data.length) := by
        rintro ⟨_,h⟩
        have : m.val ≤ data.val.length := h
        omega
      simp only [core.option.Try.branch,bind_ok,core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,
        outside,ite_false,core.option.FromResidual.from_residual]

theorem read16_reference (data : Slice Std.U8) (k : Std.Usize) : ∃ r, endian.Endian.read16 .Little data k = ok r ∧
    r.map (·.val) = (CoreLink.field (LinkBytes.bytes data.val) k.val 2).toOption :=
  reads U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError (·.val)
    (by simp only [U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE]) rfl (fun a => ⟨_,rfl,Stub.word16 a⟩) data k

theorem read32_reference (data : Slice Std.U8) (k : Std.Usize) : ∃ r, endian.Endian.read32 .Little data k = ok r ∧
    r.map (·.val) = (CoreLink.field (LinkBytes.bytes data.val) k.val 4).toOption :=
  reads U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (·.val)
    (by simp only [U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE]) rfl (fun a => ⟨_,rfl,Stub.word32 a⟩) data k

theorem read64_reference (data : Slice Std.U8) (k : Std.Usize) : ∃ r, endian.Endian.read64 .Little data k = ok r ∧
    r.map (·.val) = (CoreLink.field (LinkBytes.bytes data.val) k.val 8).toOption :=
  reads U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError (·.val)
    (by simp only [U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.SIZE]) rfl (fun a => ⟨_,rfl,Stub.word64 a⟩) data k

/-- `put_at` for a slice and any integer whose bytes are known. -/
private theorem writes {Self T : Type} {n : Std.Usize} (order : endian.ByteOrder Self) (little : order.ENDIAN = ok .Little)
    (inst : endian.Int T (Array Std.U8 n) core.array.TryFromSliceError) (size : inst.SIZE = ok n)
    (view : inst.coreconvertAsRefSelf_BytesSliceU8Inst.as_ref = Array.Insts.CoreConvertAsRefSlice.as_ref)
    (out : Slice Std.U8) (k : Std.Usize) (v : T) (a : Array Std.U8 n) (encode : inst.to_bytes v .Little = ok a)
    (room : k.val + n.val ≤ out.val.length) :
    ∃ r, endian.ByteOrder.put_at.default order inst
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out k v = ok r ∧
      CoreLink.Patch.put (LinkBytes.bytes out.val) k.val (CoreLink.putFixed n.val (Stub.unsigned a.val)) =
        .ok (LinkBytes.bytes r.val) := by
  have len : a.val.length = n.val := by simp
  obtain ⟨m,s,back,r,add,wadd,cut,copy,done,is⟩ := LeFields.store out (.from a.val (by scalar_tac)) k n (by simp) room
  refine ⟨r,?_,?_⟩
  · simp only [endian.ByteOrder.put_at.default,size,bind_ok,add,wadd,lift,core.ops.index.IndexMutSlice,cut,little,encode,view,
      Array.Insts.CoreConvertAsRefSlice.as_ref,copy,done,uncurry]
  · have bytes := LinkFields.fixed a.val
    rw [len] at bytes
    rw [← bytes,LinkFields.patched _ _ _ (by omega),is]
    simp

theorem put16_reference {Self : Type} (order : endian.ByteOrder Self) (little : order.ENDIAN = ok .Little)
    (out : Slice Std.U8) (k : Std.Usize) (v : Std.U16) (room : k.val + 2 ≤ out.val.length) :
    ∃ r, endian.ByteOrder.put_at.default order U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out k v = ok r ∧
      CoreLink.Patch.put (LinkBytes.bytes out.val) k.val (CoreLink.putFixed 2 v.val) = .ok (LinkBytes.bytes r.val) := by
  rw [← LeFields.value16 v]
  exact writes order little _ (by simp only [U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE]) rfl out k v _ rfl room

theorem put32_reference {Self : Type} (order : endian.ByteOrder Self) (little : order.ENDIAN = ok .Little)
    (out : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ out.val.length) :
    ∃ r, endian.ByteOrder.put_at.default order U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out k v = ok r ∧
      CoreLink.Patch.put (LinkBytes.bytes out.val) k.val (CoreLink.putFixed 4 v.val) = .ok (LinkBytes.bytes r.val) := by
  rw [← LeFields.value32 v]
  exact writes order little _ (by simp only [U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE]) rfl out k v _ rfl room

theorem put64_reference {Self : Type} (order : endian.ByteOrder Self) (little : order.ENDIAN = ok .Little)
    (out : Slice Std.U8) (k : Std.Usize) (v : Std.U64) (room : k.val + 8 ≤ out.val.length) :
    ∃ r, endian.ByteOrder.put_at.default order U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out k v = ok r ∧
      CoreLink.Patch.put (LinkBytes.bytes out.val) k.val (CoreLink.putFixed 8 v.val) = .ok (LinkBytes.bytes r.val) := by
  rw [← LeFields.value64 v]
  exact writes order little _ (by simp only [U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.SIZE]) rfl out k v _ rfl room

#print axioms read16_reference
#print axioms read32_reference
#print axioms read64_reference
#print axioms put16_reference
#print axioms put32_reference
#print axioms put64_reference

end FieldAccess
