import PatchLoop
import OverflowMode

/-! Check the two little-endian header fields. A short body or missing
count is rejected even when computing the next cursor would overflow. -/
open Aeneas Aeneas.Std Result patch Evidence.Field
namespace Wasm.Patch

abbrev get (s : Bytes) (i j : Std.Usize) :=
  core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨i,j⟩

theorem inside (s : Bytes) (i j : Std.Usize) (t : Bytes) (front back : List Std.U8)
    (eq : s.val = front ++ t.val ++ back) (lo : i.val = front.length)
    (hi : j.val = i.val + t.val.length) : get s i j = ok (some t) := by
  have bounds : i.val ≤ j.val ∧ j.val ≤ s.val.length := by
    rw [eq,List.length_append,List.length_append]
    omega
  unfold get core.slice.Slice.get
  simp only
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get
  split
  case isFalse h => exact (h ⟨bounds.1,bounds.2⟩).elim
  congr 2
  apply Slice.ext
  rw [Slice.from_val]
  exact segment front t.val back i.val j.val eq lo hi

theorem outside (s : Bytes) (i j : Std.Usize) (large : s.val.length < j.val) :
    get s i j = ok none := by
  simp [get,core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,Nat.not_le.mpr large]

abbrev readAt (s : Bytes) (i : Std.Usize) :=
  endian.ByteOrder.read.default (endian.Order.Insts.PatchEndianByteOrder false)
    U64.Insts.PatchEndianIntArrayU88TryFromSliceError s i

theorem plus (i j : Std.Usize) (fits : i.val + j.val ≤ Std.Usize.max) :
    ∃ k, Std.Usize.checked_add i j = some k ∧ k.val = i.val + j.val := by
  have h := Std.Usize.checked_add_bv_spec i j
  cases sum : Std.Usize.checked_add i j with
  | none => rw [sum] at h; exact (not_lt.mpr fits h).elim
  | some k => rw [sum] at h; exact ⟨k,rfl,h.2.1⟩

theorem stored (s : Bytes) (i n : Std.Usize) (front tail : List Std.U8)
    (eq : s.val = front ++ (word n).val ++ tail) (pos : i.val = front.length) :
    readAt s i = ok (some (UScalar.cast .U64 n)) := by
  have cap := Slice.length_ineq s
  rw [eq] at cap
  simp at cap
  obtain ⟨j,sum,jv⟩ := plus i 8#usize (by simp; omega)
  have read := inside s i j (word n).to_slice front tail
    (by simpa [Array.to_slice] using eq) pos (by simpa using jv)
  unfold get at read
  simp only [readAt,endian.ByteOrder.read.default,endian.Order.Insts.PatchEndianByteOrder.ENDIAN,
    Bool.false_eq_true,ite_false,bind_ok,endian.Endian.read,lift,sum,
    core.option.Try.branch,read,core.convert.TryInto.Blanket.try_into,asArray,core.result.Result.ok,
    U64.Insts.PatchEndianIntArrayU88TryFromSliceError.from_bytes,readWord]

theorem missing (s : Bytes) (i : Std.Usize) (small : s.val.length < i.val + 8) :
    readAt s i = ok none := by
  simp only [readAt,endian.ByteOrder.read.default,endian.Order.Insts.PatchEndianByteOrder.ENDIAN,
    Bool.false_eq_true,ite_false,bind_ok,endian.Endian.read,lift]
  cases sum : Std.Usize.checked_add i 8#usize with
  | none => simp only [bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some j =>
    have info := Std.Usize.checked_add_bv_spec i 8#usize
    rw [sum] at info
    have pos : j.val = i.val + 8 := by simpa using info.2.1
    have read := outside s i j (by omega)
    unfold get at read
    simp only [bind_ok,core.option.Try.branch,read,core.option.FromResidual.from_residual]

theorem header (s : Bytes) (n : Std.Usize) (tail : List Std.U8)
    (eq : s.val = (word n).val ++ tail) : readAt s 0#usize = ok (some (UScalar.cast .U64 n)) :=
  stored s 0#usize n [] tail (by simpa using eq) (by simp)

theorem short (s : Bytes) (small : s.val.length < 8) : decode s = ok none := by
  have h := missing s 0#usize (by simpa using small)
  unfold readAt at h
  simp only [decode,h,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual]

theorem incomplete (s : Bytes) (n : Std.Usize) (tail : List Std.U8)
    (eq : s.val = (word n).val ++ tail) (small : s.val.length < 16 + n.val) : decode s = ok none := by
  have size := header s n tail eq
  unfold readAt at size
  simp only [decode,size,core.option.Try.branch,bind_ok,readSize,core.result.Result.ok,lift]
  cases bodyEnd : Std.Usize.checked_add 8#usize n with
  | none => simp only [bind_ok,core.option.FromResidual.from_residual]
  | some j =>
    have info := Std.Usize.checked_add_bv_spec 8#usize n
    rw [bodyEnd] at info
    have bound : j.val = 8 + n.val := by simpa using info.2.1
    by_cases fits : j.val ≤ s.val.length
    · let data := Slice.from (s.val.slice 8 j.val) (by
        rw [List.slice_length]; have := Slice.length_ineq s; omega)
      have body : get s 8#usize j = ok (some data) := by
        simp [get,core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,
          show 8 ≤ j.val by omega,fits,data]
      unfold get at body
      obtain ⟨b,toVec,_⟩ := returned (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 data (by intros; rfl))
      have noCount := missing s j (by omega)
      unfold readAt at noCount
      simp only [bind_ok,body,toVec,noCount,core.option.FromResidual.from_residual]
    · have noBody := outside s 8#usize j (Nat.lt_of_not_ge fits)
      unfold get at noBody
      simp only [bind_ok,noBody,core.option.FromResidual.from_residual]

#print axioms header
#print axioms short
#print axioms incomplete

end Wasm.Patch
