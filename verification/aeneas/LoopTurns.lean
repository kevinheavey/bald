import Aeneas

/-! Loops in examples, one turn at a time: what a turn that goes on or ends says about the loop. Also an iterator over a list, and vectors that grow. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace LoopTurns
universe u v

theorem bound {A : Type u} {B : Type v} {x : Result A} {f : A → Result B} {y : B} (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem ok_inj {α : Type u} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem loop_cont {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)} {x z : α} (h : body x = ok (.cont z)) : loop body x = loop body z := by
  rw [loop.eq_def,h,bind_ok]

theorem loop_done {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop.eq_def,h,bind_ok]

theorem pushed {A : Type} {v w : alloc.vec.Vec A} {x : A} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases ok_inj h; simp
  · simp at h

theorem push_runs {A : Type} (v : alloc.vec.Vec A) (x : A) (room : v.val.length < Std.Usize.max) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  have : ∃ w, alloc.vec.Vec.push v x = ok w := by
    unfold alloc.vec.Vec.push
    dsimp only
    rw [dite_eq_left (by simp; omega)]
    exact ⟨_,rfl⟩
  obtain ⟨w,run⟩ := this
  exact ⟨w,run,pushed run⟩

/-- A list of base relocations as numbers. -/
def sites (v : alloc.vec.Vec (Std.U64 × Std.U16)) : List (Nat × Nat) := v.val.map fun e => (e.1.val,e.2.val)

/-- An iterator over a list, for examples. -/
def over {T : Type} : core.iter.traits.iterator.Iterator (List T) T where
  next l := ok (l.head?,l.tail)

end LoopTurns
