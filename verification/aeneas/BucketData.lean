import BucketRead

/-! Indices are promoted without loss even on a 32-bit target. -/
open Aeneas Aeneas.Std Result
namespace Evidence.Bucket

abbrev lookup := BuiltinFn Std.Usize Bytes

def names (i : Std.Usize) : Result Bytes :=
  ok (if i = 1#usize then one 97#u8 else one 99#u8)

abbrev idx (x : Std.U32) := UScalar.cast .Usize x

theorem indexEq {a b : Std.U32} : idx a = idx b ↔ a = b := by
  refine ⟨fun h => UScalar.eq_of_val_eq ?_, congrArg idx⟩
  simpa only [idx,index32] using congrArg UScalar.val h

theorem cast0 : idx 0#u32 = 0#usize := by
  apply UScalar.eq_of_val_eq
  simp [idx]

theorem cast1 : idx 1#u32 = 1#usize := by
  apply UScalar.eq_of_val_eq
  simp [idx]

theorem cast2 : idx 2#u32 = 2#usize := by
  apply UScalar.eq_of_val_eq
  simp [idx]

theorem cast3 : idx 3#u32 = 3#usize := by
  apply UScalar.eq_of_val_eq
  simp [idx]

theorem rows (x : Std.U32) :
    x = 0#u32 ∨ x = 1#u32 ∨ x = 2#u32 ∨ 3#usize ≤ idx x := by
  have h := index32 x
  change (idx x).val = _ at h
  by_cases h0 : x.val = 0
  · exact .inl (UScalar.eq_of_val_eq h0)
  by_cases h1 : x.val = 1
  · exact .inr (.inl (UScalar.eq_of_val_eq h1))
  by_cases h2 : x.val = 2
  · exact .inr (.inr (.inl (UScalar.eq_of_val_eq h2)))
  right; right; right
  scalar_tac

theorem modOne (x : Std.Usize) : x % 1#usize = ok 0#usize := by
  obtain ⟨v,h,e⟩ := returned (UScalar.rem_spec x (y := 1#usize) (by scalar_tac))
  rw [h]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  simpa [Nat.mod_one] using e

abbrev Marks := Slice Bool

def seen (a b : Bool) : Marks := .from [a,b] (by scalar_tac)
def reached (a b : Bool) : Marks := .from [false,a,b] (by scalar_tac)
def next (a b : Std.U32) : Cells := slots [0#u32,a,b] (by scalar_tac)
def chains (a b : Std.U32) : Cells := slots [a,b] (by scalar_tac)

theorem seenA (a b : Bool) : (reached a b).index_usize 1#usize = ok a := by
  simp [reached,Slice.index_usize]

theorem seenB (a b : Bool) : (reached a b).index_usize 2#usize = ok b := by
  simp [reached,Slice.index_usize]

theorem markA (a b : Bool) : (reached a b).update 1#usize true = ok (reached true b) := by
  simp [reached,Slice.update]

theorem markB (a b : Bool) : (reached a b).update 2#usize true = ok (reached a true) := by
  simp [reached,Slice.update]

theorem linkA (a b : Std.U32) : (next a b).index_usize 1#usize = ok (cell a) := by
  simp [next,slots,Slice.index_usize]

theorem linkB (a b : Std.U32) : (next a b).index_usize 2#usize = ok (cell b) := by
  simp [next,slots,Slice.index_usize]

end Evidence.Bucket
