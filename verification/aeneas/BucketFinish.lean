import BucketVisit

/-! Successful traversal alone is insufficient. The final check must
also rule out termination after just one exported symbol. -/
open Aeneas Aeneas.Std Result buckets
namespace Evidence.Bucket

noncomputable def finish (complete : Marks → Result Answer) (r : Answer × Marks) :=
  match r.1 with
  | .Ok _ => complete r.2
  | .Err e => ok (.Err e : Answer)

def sysvMiss : Answer := .Err (toStr "unreachable SysV hash symbol")
def gnuMiss : Answer := .Err (toStr "unreachable GNU hash symbol")

theorem sysvComplete (x y : Bool) :
    complete_sysv (reached x y) = ok (if x && y then .Ok () else sysvMiss) := by
  cases x <;> cases y <;>
    simp [complete_sysv,reached,core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      Slice.length,core.slice.Slice.contains,core.cmp.impls.PartialEqBool.eq,pure,-bind_pure_comp,sysvMiss]

theorem gnuComplete (x y : Bool) :
    complete_gnu (seen x y) = ok (if x && y then .Ok () else gnuMiss) := by
  cases x <;> cases y <;>
    simp [complete_gnu,seen,core.slice.Slice.contains,core.cmp.impls.PartialEqBool.eq,pure,-bind_pure_comp,gnuMiss]

noncomputable def test (a b : Std.U32) (x y : Bool) (h : Std.Usize) :=
  walk a b x y h >>= finish complete_sysv

theorem allSeen (a b h : Std.U32) :
    test a b true true (idx h) = ok (if h = 0#u32 then .Ok () else invalid) := by
  have over (bad : 3#usize ≤ idx h) : h ≠ 0#u32 := by
    intro z
    rw [z,cast0] at bad
    scalar_tac
  rcases rows h with rfl|rfl|rfl|bad
  · simp [test,cast0,stop,finish,sysvComplete]
  · simp [test,cast1,revisitA,finish,invalid]
  · simp [test,cast2,revisitB,finish,invalid]
  · simp [test,reject _ _ _ _ _ bad,over bad,finish,invalid]

end Evidence.Bucket
