import BucketStart

/-! The outer enumeration borrows the vector and returns it to the
final coverage check after visiting the single bucket. -/
open Aeneas Aeneas.Std Result buckets
open Aeneas.Std.core.result.Result.Insts
namespace Evidence.Bucket

noncomputable def heads (b : Std.U64) (a c : Std.U32) (it : Heads) (s : Marks) :=
  check_gnu_loop lookup it names (bloomBytes b) (chains a c) ⟨s⟩
    1#usize 1#usize 6#u32 1#usize

theorem endGnu (b : Std.U64) (h a c : Std.U32) (s : Marks) :
    heads b a c (endAt h) s = complete_gnu s := by
  rw [heads,check_gnu_loop,loop.eq_def]
  simp only [check_gnu_loop.body,noHeads,bind_ok,deref]
  cases e : complete_gnu s <;> simp

theorem beginGnu (b : Std.U64) (h a c : Std.U32) (r : Answer) (s : Marks)
    (visited : gnuVisit b h a c = ok (r,s)) :
    heads b a c (beginAt h) (seen false false) = finish complete_gnu (r,s) := by
  have done := endGnu b h a c s
  unfold heads check_gnu_loop at done ⊢
  unfold gnuVisit table at visited
  rw [loop.eq_def]
  simp only [check_gnu_loop.body,firstHead,uncurry,bind_ok,lift,alloc.vec.Vec.deref_mut,visited]
  cases r with
  | Ok u =>
    cases u
    simpa only [CoreOpsTry.branch,bind_ok,finish,check_gnu_loop.body,uncurry,lift,
      alloc.vec.Vec.deref_mut] using done
  | Err e => simp only [CoreOpsTry.branch,bind_ok,propagate,finish]

theorem oneHead (b : Std.U64) (h a c : Std.U32) :
    checks (heads b a c (beginAt h) (seen false false)) (gnuShape b h a c) := by
  have valid := visitAll b h a c
  cases e : gnuVisit b h a c with
  | ret pair =>
    obtain ⟨r,s⟩ := pair
    rw [beginGnu b h a c r s e]
    simpa [e] using valid
  | _ => simp [e,checks] at valid

#print axioms oneHead
end Evidence.Bucket
