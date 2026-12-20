import BucketData

/-! One bucket with an arbitrary starting row. Both validators walk
the head slice with exactly the same enumerator. -/
open Aeneas Aeneas.Std Result Evidence.Field
open Aeneas.Std.core.iter.adapters.enumerate
namespace Evidence.Bucket

abbrev Heads := Enumerate (core.slice.iter.Iter Four)

def headAt (h : Std.U32) : Cells := slots [h] (by scalar_tac)

def beginAt (h : Std.U32) : Heads := ⟨⟨headAt h,0⟩,0#usize⟩
def endAt (h : Std.U32) : Heads := ⟨⟨headAt h,1⟩,1#usize⟩

private theorem oneMore : 0#usize + 1#usize = ok 1#usize := by
  obtain ⟨_,run,eq⟩ := returned (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  rw [run]
  apply congrArg ok
  scalar_tac

theorem firstHead (h : Std.U32) :
    IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Four)
      (beginAt h) = ok (some (0#usize,cell h),endAt h) := by
  simp [IteratorEnumerate.next,beginAt,endAt,core.slice.iter.IteratorSliceIter.next,
    headAt,slots,oneMore]

theorem noHeads (h : Std.U32) :
    IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Four)
      (endAt h) = ok (none,endAt h) := by
  simp [IteratorEnumerate.next,endAt,core.slice.iter.IteratorSliceIter.next,headAt,slots]

theorem deref (s : Marks) : alloc.vec.Vec.deref ⟨s⟩ = s := by
  apply Slice.ext
  simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]

theorem propagate (e : Str) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame Str) (.Err e) = ok (.Err e) :=
  bind_ok e (fun v => ok (core.result.Result.Err v : Answer))

end Evidence.Bucket
