import BucketOuter
import BucketDimensions

/-! X137. A single SysV bucket with a null row and two exported
symbols. All three indices are arbitrary 32-bit words. -/
open Aeneas Aeneas.Std Result buckets
namespace Evidence.Bucket

def sysvWords (h a b : Std.U32) := [1#u32,3#u32,h,0#u32,a,b]
def sysvBytes (h a b : Std.U32) := packed (sysvWords h a b) (by simp [sysvWords]; scalar_tac)

private theorem header (h a b : Std.U32) :
    check_sysv lookup (sysvBytes h a b) 3#usize names =
      check_sysv_loop lookup (beginAt h) names 1#usize (next a b) ⟨reached false false⟩ := by
  let records := slots (sysvWords h a b) (by simp [sysvWords]; scalar_tac)
  let words := slots [h,0#u32,a,b] (by scalar_tac)
  have len : records.len = 6#usize := by
    apply UScalar.eq_of_val_eq
    simp [records,slots,sysvWords]
  have len' : words.len = 4#usize := by
    apply UScalar.eq_of_val_eq
    simp [words,slots]
  have zero : records.index_usize 0#usize = ok (cell 1#u32) := by
    simp [records,slots,sysvWords,Slice.index_usize]
  have one : records.index_usize 1#usize = ok (cell 3#u32) := by
    simp [records,slots,sysvWords,Slice.index_usize]
  have table : core.slice.index.SliceIndexRangeUsizeSlice.index
      ⟨2#usize,6#usize⟩ records = ok words := by
    simp [core.slice.index.SliceIndexRangeUsizeSlice.index,records,words,slots,sysvWords,
      Slice.length,List.slice]
  have null : (next a b).index_usize 0#usize = ok (cell 0#u32) := by
    simp [next,slots,Slice.index_usize]
  have init := startEmpty 3#usize (reached false false) (by simp [reached])
  simp only [check_sysv,sysvBytes,splitCells,bind_ok,uncurry]
  simp only [show slots (sysvWords h a b) (by simp [sysvWords];scalar_tac) = records from rfl,
    len,ite_eq_left (show 6#usize ≥ 2#usize by scalar_tac),zero,one,bind_ok,
    subtraction 6#usize 0#usize 6#usize (by simp),subtraction 6#usize 2#usize 4#usize (by simp),
    table,lift,wordCell]
  simp only [← show idx 1#u32 = UScalar.cast .Usize 1#u32 from rfl,
    ← show idx 3#u32 = UScalar.cast .Usize 3#u32 from rfl,cast1,cast3,len',
    checkedSub 4#usize 1#usize 3#usize (by simp),sameLength,bind_ok]
  unfold next at null
  simp [words,parts,next,null,wordCell,init,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,beginAt]

theorem sysvTable (h a b : Std.U32) :
    check_sysv lookup (sysvBytes h a b) 3#usize names
      ⦃ r => r = .Ok () ↔ bothOrders h a b ⦄ := by
  rw [header]
  exact singleBucket h a b

#print axioms sysvTable
end Evidence.Bucket
