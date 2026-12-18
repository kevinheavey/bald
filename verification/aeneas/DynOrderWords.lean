import RelocKey
import RelrOctets
import IteratorIndex

/-! The sort sees little-endian records even for a big-endian target.
Both word loads, including their range checks and array conversions,
succeed for a full record. -/
open Aeneas Aeneas.Std Result bald_output_reloc_order
namespace Relr.Dynamic.Order.Extracted
open Relr.Extracted.Reader
set_option maxHeartbeats 1500000

variable {N : Std.Usize}
abbrev LayoutOf (N : Std.Usize) := Layout (Std.Array Std.U8 N)
abbrev load (t : LayoutOf N) (w : Std.Usize) (a : Std.Array Std.U8 N) :=
  records.closure.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call false t (w,a)

private theorem portion (a : Std.Array Std.U8 N) (i n : Std.Usize)
    (fit : i.val + n.val ≤ N.val) :
    ∃ (j : Std.Usize) (s : Slice Std.U8) (b : Std.Array Std.U8 n),
      (i + n : Result Std.Usize) = ok j ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a ⟨i,j⟩ = ok s ∧
      core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 s = ok (.Ok b) ∧
      b.val = (a.val.drop i.val).take n.val := by
  obtain ⟨j,inc,hj⟩ := Relr.Dynamic.Extracted.returned
    (Usize.add_spec (x := i) (y := n) (by scalar_tac))
  change j.val = i.val + n.val at hj
  have len : n.val ≤ N.val - i.val := by omega
  let bs := (a.val.drop i.val).take n.val
  have size : bs.length = n.val := by simp [bs,len]
  refine ⟨j,.from bs (by rw [size]; scalar_tac),.from bs size,inc,?_,?_,by simp [bs]⟩
  · simp [core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index,
      hj,fit,List.slice,bs]
  · simp [core.array.TryFromArrayCopySlice.try_from,size]

def word (a : Std.Array Std.U8 N) (i w : Nat) : Nat :=
  value (((a.val.drop i).take w).map UScalar.val)

theorem load32 (t : LayoutOf N) (a : Std.Array Std.U8 N) (i : Std.Usize)
    (fit : i.val + 4 ≤ N.val) :
    ∃ v, load t 4#usize a i = ok v ∧ v.val = word a i.val 4 ∧ v.val < 2^32 := by
  obtain ⟨j,s,b,inc,h,conv,bytes⟩ := portion a i 4#usize (by simpa using fit)
  let x := core.num.U32.from_le_bytes b
  simp at h
  refine ⟨core.convert.num.FromU64U32.from x,?_,?_,?_⟩
  · simp [load,records.closure.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call,
      inc,h,conv,core.result.Result.unwrap,lift,x]
  · have le : x.val < 2^32 := x.bv.isLt
    change (BitVec.setWidth 64 x.bv).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by change x.val < 2^64; omega)]
    change ((BitVec.fromLEBytes (b.val.map Std.U8.bv)).cast (by simp)).toNat = _
    rw [BitVec.toNat_cast, little, List.map_map, bytes]
    simp [word, Function.comp_def]

  · change (BitVec.setWidth 64 x.bv).toNat < 2^32
    rw [BitVec.toNat_setWidth_of_le (by decide)]
    exact x.bv.isLt

theorem load64 (t : LayoutOf N) (a : Std.Array Std.U8 N) (i : Std.Usize)
    (fit : i.val + 8 ≤ N.val) :
    ∃ v, load t 8#usize a i = ok v ∧ v.val = word a i.val 8 := by
  obtain ⟨j,s,b,inc,h,conv,bytes⟩ := portion a i 8#usize (by simpa using fit)
  simp at h
  refine ⟨core.num.U64.from_le_bytes b,?_,?_⟩
  · simp [load,records.closure.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call,
      inc,h,conv,core.result.Result.unwrap]
  · change ((BitVec.fromLEBytes (b.val.map Std.U8.bv)).cast (by simp)).toNat = _
    rw [BitVec.toNat_cast, little, List.map_map, bytes]
    simp [word, Function.comp_def]

#print axioms load32
#print axioms load64
end Relr.Dynamic.Order.Extracted
