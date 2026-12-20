import BucketIterator
import BucketReach

/-! Connect the chain walk to the outer enumeration, including
the mutable vector returned through the slice borrow. -/
open Aeneas Aeneas.Std Result buckets
open Aeneas.Std.core.result.Result.Insts
namespace Evidence.Bucket

theorem endSysv (h a b : Std.U32) (s : Marks) :
    check_sysv_loop lookup (endAt h) names 1#usize (next a b) ⟨s⟩ = complete_sysv s := by
  rw [check_sysv_loop,loop.eq_def]
  simp only [check_sysv_loop.body,noHeads,bind_ok,deref]
  cases e : complete_sysv s <;> simp

theorem visits (h a b : Std.U32) :
    visit_sysv lookup 0#usize 1#usize (cell h) (next a b) (reached false false) names =
      walk a b false false (idx h) := by
  have len : (next a b).len = 3#usize := by
    apply UScalar.eq_of_val_eq
    simp [next,slots]
  simp only [visit_sysv,walk,wordCell,lift,bind_ok,len,idx]

theorem fromHead (h a b : Std.U32) (r : Answer) (s : Marks)
    (visited : walk a b false false (idx h) = ok (r,s)) :
    check_sysv_loop lookup (beginAt h) names 1#usize (next a b) ⟨reached false false⟩ =
      finish complete_sysv (r,s) := by
  have done := endSysv h a b s
  unfold check_sysv_loop at done ⊢
  rw [loop.eq_def]
  simp only [check_sysv_loop.body,firstHead,uncurry,bind_ok,lift,alloc.vec.Vec.deref_mut,visits,visited]
  cases r with
  | Ok u =>
    cases u
    simpa only [CoreOpsTry.branch,bind_ok,finish,check_sysv_loop.body,uncurry,lift,alloc.vec.Vec.deref_mut] using done
  | Err e =>
    simp only [CoreOpsTry.branch,bind_ok,propagate,finish]

theorem singleBucket (h a b : Std.U32) :
    checks (check_sysv_loop lookup (beginAt h) names 1#usize (next a b) ⟨reached false false⟩)
      (bothOrders h a b) := by
  have valid := reach h a b
  unfold test at valid
  cases e : walk a b false false (idx h) with
  | ret pair =>
    obtain ⟨r,s⟩ := pair
    rw [fromHead h a b r s e]
    simpa [e] using valid
  | _ => simp [e,checks] at valid

#print axioms singleBucket
end Evidence.Bucket
