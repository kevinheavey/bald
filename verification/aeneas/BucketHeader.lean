import OverflowMode
import BucketSize
import BucketImage
import BucketEnumerate

/-! X138. The complete 36-byte GNU table at rows 1 and 2, including
all 64 bits of the filter and every possible head and chain word. -/
open Aeneas Aeneas.Std Result buckets
open OverflowMode
namespace Evidence.Bucket

theorem skipHeader (b : Std.U64) (h a c : Std.U32) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨4#usize,9#usize⟩ (records b h a c) =
      ok (payload b h a c) := by
  simp [core.slice.index.SliceIndexRangeUsizeSlice.index,records,payload,Slice.length,List.slice]

theorem skipFilter (b : Std.U64) (h a c : Std.U32) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨2#usize⟩ (payload b h a c) =
      ok (slots [h,a,c] (by scalar_tac)) := by
  simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index,payload,Slice.length,slots,Slice.drop]

set_option maxHeartbeats 1000000 in
theorem dimensions (b : Std.U64) (h a c : Std.U32) :
    check_gnu lookup (gnuBytes b h a c) ⟨1#usize,3#usize⟩ names =
      heads b a c (beginAt h) (seen false false) := by
  have len : (records b h a c).len = 9#usize := by
    apply UScalar.eq_of_val_eq
    simp [records]
  have len' : (payload b h a c).len = 5#usize := by
    apply UScalar.eq_of_val_eq
    simp [payload]
  have zero : (records b h a c).index_usize 0#usize = ok (cell 1#u32) := by
    simp [records,Slice.index_usize]
  have one : (records b h a c).index_usize 1#usize = ok (cell 1#u32) := by
    simp [records,Slice.index_usize]
  have two : (records b h a c).index_usize 2#usize = ok (cell 1#u32) := by
    simp [records,Slice.index_usize]
  have three : (records b h a c).index_usize 3#usize = ok (cell 6#u32) := by
    simp [records,Slice.index_usize]
  have init := startEmpty 2#usize (seen false false) (by simp [seen])
  simp only [check_gnu,nineWords,bind_ok,uncurry,len,
    ite_eq_left (show 9#usize ≥ 4#usize by scalar_tac),zero,one,two,three,
    subtraction 9#usize 0#usize 9#usize (by simp),
    subtraction 9#usize 4#usize 5#usize (by simp),skipHeader,lift,wordCell,pairCount]
  simp only [← show idx 1#u32 = UScalar.cast .Usize 1#u32 from rfl,cast1]
  simp [singlePower,twice,plusHead,plusLinks,len',sameLength,mulSize (timesOne 8#usize),mulSize (timesOne 2#usize),
    addSize (increment 16#usize 8#usize 24#usize (by simp)),bloomWindow,skipFilter,parts,init,
    core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,heads,beginAt,chains]

theorem gnuTable (b : Std.U64) (h a c : Std.U32) :
    check_gnu lookup (gnuBytes b h a c) ⟨1#usize,3#usize⟩ names
      ⦃ r => r = .Ok () ↔ gnuShape b h a c ⦄ := by
  rw [dimensions]
  exact oneHead b h a c

#print axioms gnuTable
end Evidence.Bucket
