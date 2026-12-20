import BucketData

/-! One step of the extracted loop. The two flags refer to real
symbols. The null row is never marked. -/
open Aeneas Aeneas.Std Result ControlFlow buckets
namespace Evidence.Bucket

abbrev invalid : Answer := .Err (toStr "invalid or repeated SysV hash row")

noncomputable def walk (a b : Std.U32) (x y : Bool) (i : Std.Usize) :=
  visit_sysv_loop lookup 0#usize 1#usize (next a b) (reached x y) names 3#usize i

theorem stop (a b : Std.U32) (x y : Bool) :
    walk a b x y 0#usize = ok (.Ok (),reached x y) := by
  rw [walk, visit_sysv_loop,loop.eq_def]
  simp [visit_sysv_loop.body]

theorem reject (a b : Std.U32) (x y : Bool) (i : Std.Usize) (over : 3#usize ≤ i) :
    walk a b x y i = ok (invalid,reached x y) := by
  have nonzero : i ≠ 0#usize := by scalar_tac
  rw [walk, visit_sysv_loop,loop.eq_def]
  simp [visit_sysv_loop.body,nonzero,over,invalid]

theorem revisitA (a b : Std.U32) (y : Bool) :
    walk a b true y 1#usize = ok (invalid,reached true y) := by
  rw [walk, visit_sysv_loop,loop.eq_def]
  simp [visit_sysv_loop.body,seenA,invalid]

theorem revisitB (a b : Std.U32) (x : Bool) :
    walk a b x true 2#usize = ok (invalid,reached x true) := by
  rw [walk, visit_sysv_loop,loop.eq_def]
  simp [visit_sysv_loop.body,seenB,invalid]

theorem followA (a b : Std.U32) (y : Bool) :
    walk a b false y 1#usize = walk a b true y (idx a) := by
  unfold walk visit_sysv_loop
  rw [loop.eq_def]
  simp [visit_sysv_loop.body,seenA,lookup,BuiltinFn,names,sysvA,modOne,
    lift,markA,linkA,wordCell,idx]

theorem followB (a b : Std.U32) (x : Bool) :
    walk a b x false 2#usize = walk a b x true (idx b) := by
  unfold walk visit_sysv_loop
  rw [loop.eq_def]
  simp [visit_sysv_loop.body,seenB,lookup,BuiltinFn,names,sysvC,modOne,
    lift,markB,linkB,wordCell,idx]

end Evidence.Bucket
