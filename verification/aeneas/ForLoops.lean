import PartialLoop
import Straight

/-! Loops over the elements of a slice, read backwards: if the loop returns, an invariant about what it has read holds. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace ForLoops

private theorem same {α : Type _} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- `rem` lists what the iterator still gives. -/
def Reads {I T U : Type} (next : I → Result (Option T × I)) (rem : I → List U) (f : I → T → U) : Prop :=
  ∀ it o it', next it = ok (o,it') → match o with
    | none => rem it = []
    | some x => rem it = f it x :: rem it'

theorem over {I S U Y : Type} {rem : I → List U} {body : I × S → Result (ControlFlow (I × S) Y)} (inv : List U → S → Prop) {post : Y → Prop} {it : I} {s : S} {y : Y}
    (ran : loop body (it,s) = ok y) (start : inv [] s)
    (step : ∀ seen jt t r, rem it = seen ++ rem jt → inv seen t → body (jt,t) = ok r → match r with
      | done y => rem jt = [] ∧ (inv (rem it) t → post y)
      | cont (jt',t') => ∃ x, rem jt = x :: rem jt' ∧ inv (seen ++ [x]) t') : post y := by
  refine PartialLoop.returns (fun x : I × S => ∃ seen, rem it = seen ++ rem x.1 ∧ inv seen x.2) post ?_ ⟨[],rfl,start⟩ ran
  rintro ⟨jt,t⟩ r ⟨seen,cut,here⟩ run
  have := step seen jt t r cut here run
  cases r with
  | done y =>
    obtain ⟨none_,last⟩ := this
    dsimp only at cut here
    rw [none_,List.append_nil] at cut
    exact last (cut ▸ here)
  | cont z =>
    obtain ⟨jt',t'⟩ := z
    obtain ⟨x,is,next⟩ := this
    exact ⟨seen ++ [x],by dsimp only at cut ⊢; rw [cut,is]; simp,next⟩

/-- The same, where the loop may also end early. -/
theorem over_early {I S U Y : Type} {rem : I → List U} {body : I × S → Result (ControlFlow (I × S) Y)} (inv : List U → S → Prop) {post : Y → Prop} {it : I} {s : S} {y : Y}
    (ran : loop body (it,s) = ok y) (start : inv [] s)
    (step : ∀ seen jt t r, rem it = seen ++ rem jt → inv seen t → body (jt,t) = ok r → match r with
      | done y => rem jt = [] ∧ (inv (rem it) t → post y) ∨ post y
      | cont (jt',t') => ∃ x, rem jt = x :: rem jt' ∧ inv (seen ++ [x]) t') : post y := by
  refine PartialLoop.returns (fun x : I × S => ∃ seen, rem it = seen ++ rem x.1 ∧ inv seen x.2) post ?_ ⟨[],rfl,start⟩ ran
  rintro ⟨jt,t⟩ r ⟨seen,cut,here⟩ run
  have := step seen jt t r cut here run
  cases r with
  | done y =>
    rcases this with ⟨none_,last⟩ | early
    · dsimp only at cut here
      rw [none_,List.append_nil] at cut
      exact last (cut ▸ here)
    · exact early
  | cont z =>
    obtain ⟨jt',t'⟩ := z
    obtain ⟨x,is,next⟩ := this
    exact ⟨seen ++ [x],by dsimp only at cut ⊢; rw [cut,is]; simp,next⟩

section
variable {T : Type}

/-- What the iterator of a slice still gives. -/
def left (it : core.slice.iter.Iter T) : List T := it.slice.val.drop it.i

theorem reads : Reads (core.slice.iter.IteratorSliceIter.next (T := T)) left fun _ x => x := by
  intro it o it' h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · rename_i more
    simp only [ok.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact List.drop_eq_getElem_cons (by simpa using more)
  · rename_i no
    simp only [ok.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact List.drop_eq_nil_of_le (by simpa using no)

/-- What a numbered iterator of a slice still gives, with the numbers. -/
def numbered (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)) : List (T × Nat) := (left it.iter).zipIdx it.count.val

theorem reads_numbered : Reads (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T)) numbered
    fun _ x => (x.2,x.1.val) := by
  intro it o it' h
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at h
  obtain ⟨⟨o1,rest⟩,one,h⟩ := PartialLoop.bound h
  have one := reads _ _ _ one
  cases o1 with
  | none =>
    cases same h
    simp only at one
    simp [numbered,one]
  | some x =>
    obtain ⟨n,add,h⟩ := PartialLoop.bound h
    cases same h
    have : n.val = it.count.val + 1 := by
      have := UScalar.add_equiv it.count 1#usize
      rw [add] at this
      simpa using this.2.1
    simp only at one
    simp [numbered,one,this,List.zipIdx_cons]

/-- What a vector that is taken apart still gives. -/
theorem reads_vec : Reads (alloc.vec.into_iter.IteratorIntoIter.next (T := T)) (fun v => alloc.vec.Vec.val v) fun _ x => x := by
  intro it o it' h
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · rename_i none_; cases same h; exact none_
  · rename_i a l some_
    cases same h
    simp [some_]

/-- The numbers that a range still gives. -/
def ahead (r : core.ops.range.Range Std.Usize) : List Nat := List.range' r.start.val (r.end.val - r.start.val)

theorem reads_range : Reads (core.iter.range.IteratorRange.next core.iter.range.StepUsize) ahead fun _ x => x.val := by
  intro it o it' h
  by_cases more : it.start.val < it.end.val
  · obtain ⟨⟨o1,r1⟩,run,one,two,three⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec it more)
    rw [run] at h
    cases same h
    subst one
    simp only [ahead,two,three]
    rw [show it.end.val - it.start.val = (it.end.val - (it.start.val + 1)) + 1 by omega,List.range'_succ]
  · obtain ⟨⟨o1,r1⟩,run,one,two⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rw [run] at h
    cases same h
    subst one
    simp only [ahead]
    rw [show it.end.val - it.start.val = 0 by omega]; rfl
end
end ForLoops
