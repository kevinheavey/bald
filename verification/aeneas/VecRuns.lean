import ParseLoops

/-! What a vector holds after `push` and `extend` returned. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace ParseRun

theorem vec_pushed {T : Type} {v w : alloc.vec.Vec T} {x : T} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [← same h]; simp
  · exact (failed h).elim

theorem vec_next {α : Type} {it it' : alloc.vec.into_iter.IntoIter α} {o} (h : alloc.vec.into_iter.IteratorIntoIter.next it = ok (o,it')) :
    (o = none ∧ alloc.vec.Vec.val it = []) ∨ ∃ x, o = some x ∧ alloc.vec.Vec.val it = x :: alloc.vec.Vec.val it' := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · cases same h; exact .inl ⟨rfl,by assumption⟩
  · rename_i hd tl is
    cases same h; exact .inr ⟨hd,rfl,is.trans (congrArg (hd :: ·) (alloc.vec.Vec.from_val tl _).symm)⟩

/-- A vector at the end of another. -/
theorem extended {α : Type} {v w u : alloc.vec.Vec α} (h : alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec α) v w = ok u) :
    u.val = v.val ++ w.val := by
  unfold alloc.vec.Vec.extend at h
  peel h with it start
  obtain rfl : w = it := same start
  refine loop_ok (fun x : alloc.vec.Vec α × alloc.vec.into_iter.IntoIter α => x.1.val ++ alloc.vec.Vec.val x.2 = v.val ++ w.val)
    (fun x => (alloc.vec.Vec.val x.2).length) (fun u => u.val = v.val ++ w.val) ?_ ?_ _ _ rfl h
  · rintro ⟨v1,it⟩ y inv step
    unfold alloc.vec.Vec.extendStep at step
    peel step with r next
    obtain ⟨o,rest⟩ := r
    rcases vec_next next with ⟨rfl,_⟩ | ⟨x,rfl,is⟩
    · cases same step
    · peel step with out more
      cases same step
      change v1.val ++ alloc.vec.Vec.val it = _ at inv
      show out.val ++ alloc.vec.Vec.val rest = _ ∧ (alloc.vec.Vec.val rest).length < (alloc.vec.Vec.val it).length
      rw [vec_pushed more,is,← inv,is]
      simp
  · rintro ⟨v1,it⟩ y inv step
    unfold alloc.vec.Vec.extendStep at step
    peel step with r next
    obtain ⟨o,rest⟩ := r
    rcases vec_next next with ⟨rfl,is⟩ | ⟨x,rfl,is⟩
    · cases same step
      change v1.val ++ alloc.vec.Vec.val it = _ at inv
      rw [is,List.append_nil] at inv; exact inv
    · peel step with out more
      cases same step

end ParseRun
