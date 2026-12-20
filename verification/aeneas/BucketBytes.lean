import FieldWords

/-! Work with the actual little-endian file representation. In
particular the null chain occupies a complete word. -/
open Aeneas Aeneas.Std Result
open Evidence.Field
namespace Evidence.Bucket

abbrev Bytes := Slice Std.U8
abbrev Cells := Slice Four
abbrev Answer := core.result.Result Unit Str

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

theorem allBytes {n : Std.Usize} (a : Std.Array Std.U8 n) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      a.to_slice ⟨n⟩ = ok a.to_slice := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ a.to_slice = _
  rw [core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · apply congrArg ok
    apply Slice.ext
    simp only [Std.Array.to_slice,Slice.from_val,List.slice,Nat.sub_zero,List.drop_zero]
    exact List.take_of_length_le a.property.le
  · rename_i h
    simp [Slice.length,Std.Array.to_slice] at h

abbrev cell (x : Std.U32) := core.num.U32.to_le_bytes x

def slots (xs : List Std.U32) (h : xs.length ≤ Std.Usize.max) : Cells :=
  .from (xs.map cell) (by simpa using h)

theorem flatSize (xs : List Four) : (xs.flatMap (·.val)).length = 4 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,x.property,ih,List.length_cons]
    simp
    omega

def packed (xs : List Std.U32) (h : 4 * xs.length ≤ Std.Usize.max) : Bytes :=
  .from ((xs.map cell).flatMap (·.val)) (by rw [flatSize,List.length_map]; exact h)

theorem splitCells (xs : List Std.U32) (h : 4 * xs.length ≤ Std.Usize.max) :
    core.slice.Slice.as_chunks 4#usize (packed xs h) =
      ok (slots xs (by omega),Slice.from [] (by simp)) :=
  core.slice.Slice.as_chunks.exact _ _ _ (by simp) (by simp only [packed,slots,Slice.from_val])

theorem index32 (x : Std.U32) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
  have bound : x.val < 2^32 := x.bv.isLt
  change x.val < 2^System.Platform.numBits
  rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> omega

#print axioms splitCells
end Evidence.Bucket
