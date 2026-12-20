import BucketData
import BucketProbes

/-! Address the first and second chain entries and the complete
eight-byte probe word without assuming the host pointer width. -/
open Aeneas Aeneas.Std Result
namespace Evidence.Bucket

def bloomBytes (x : Std.U64) : Bytes := (core.num.U64.to_le_bytes x).to_slice

theorem fromZero (b : Std.U64) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      (bloomBytes b) ⟨0#usize⟩ = ok (bloomBytes b) := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨0#usize⟩ _ = _
  rw [core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  split
  · apply congrArg ok
    apply Slice.ext
    simp
  · rename_i h
    simp [Slice.length] at h

theorem longBloom (b : Std.U64) : buckets.long (bloomBytes b) = ok b := longCell b

theorem increment (a b c : Std.Usize) (eq : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨x,e,v⟩ := returned (UScalar.add_spec (x := a) (y := b) (by rw [eq]; scalar_tac))
  exact e.trans (congrArg ok (UScalar.eq_of_val_eq (v.trans eq)))

theorem chainA (a c : Std.U32) : (chains a c).index_usize 0#usize = ok (cell a) := by
  simp [chains,slots,Slice.index_usize]

theorem chainC (a c : Std.U32) : (chains a c).index_usize 1#usize = ok (cell c) := by
  simp [chains,slots,Slice.index_usize]

theorem firstMark (x y : Bool) : (seen x y).index_usize 0#usize = ok x := by
  simp [seen,Slice.index_usize]

theorem secondMark (x y : Bool) : (seen x y).index_usize 1#usize = ok y := by
  simp [seen,Slice.index_usize]

theorem offsetZero : 0#usize * 8#usize = ok 0#usize := by
  obtain ⟨x,e,v⟩ := returned (UScalar.mul_spec (x := 0#usize) (y := 8#usize) (by scalar_tac))
  rw [e]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  simpa using v

end Evidence.Bucket
