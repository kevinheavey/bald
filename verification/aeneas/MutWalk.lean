import PartialLoop
import ParseRun

/-! Loops that change each element of a slice in turn. What was written so far is a list, and the rest of the slice is as before. -/
open Aeneas Aeneas.Std Result
open core.slice.iter (IterMut)
namespace MutWalk

/-- `back` puts the elements `done` in front of what an iterator still has. -/
structure Walk {T : Type} (s : Slice T) (it : IterMut T) (back : IterMut T → IterMut T) (done : List T) : Prop where
  slice : it.slice = s
  place : it.i = done.length
  puts : ∀ im : IterMut T, im.slice.val.length = s.val.length → (back im).slice.val = done ++ im.slice.val.drop done.length

theorem starts {T : Type} (s : Slice T) : Walk s ⟨s,0⟩ (fun im => im) [] := ⟨rfl,rfl,fun _ _ => rfl⟩

theorem next_ok {T : Type} {s : Slice T} {it it' : IterMut T} {back : IterMut T → IterMut T} {done : List T} {o put} (h : Walk s it back done)
    (ran : core.slice.iter.IteratorIterMut.next it = ok (o,it',put)) :
    (o = none ∧ s.val.length ≤ done.length ∧ (back (put it' none)).slice.val = done ++ s.val.drop done.length) ∨
      ∃ x, o = some x ∧ s.val[done.length]? = some x ∧ ∀ y, Walk s it' (fun im => back (put im (some y))) (done ++ [y]) := by
  obtain ⟨rfl,at_,puts⟩ := h
  unfold core.slice.iter.IteratorIterMut.next at ran
  split at ran
  · rename_i lt
    have lt : done.length < it.slice.val.length := by simpa [at_] using lt
    cases ParseRun.same ran
    refine .inr ⟨_,rfl,?_,fun y => ⟨rfl,by simp [at_],fun im len => ?_⟩⟩
    · rw [List.getElem?_eq_getElem lt]
      simp only [← at_]
      rfl
    · have := puts {im with slice := im.slice.setAtNat it.i y} (by simpa using len)
      dsimp only
      rw [this]
      have set_ : (im.slice.setAtNat it.i y).val = im.slice.val.set done.length y := by simp [at_,Slice.setAtNat]
      rw [set_,List.append_assoc]
      congr 1
      have lt : done.length < im.slice.val.length := len ▸ lt
      rw [List.drop_eq_getElem_cons (by simpa using lt)]
      simp [List.drop_set]
  · rename_i ge
    cases ParseRun.same ran
    refine .inl ⟨rfl,by simpa [at_] using ge,puts it rfl⟩

#print axioms next_ok
end MutWalk
