import PartialLoop

/-! A translated loop over `iter_mut`. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace EachMut

theorem drop_set {α : Type} (xs : List α) (i : Nat) (x : α) (valid : i < xs.length) : (xs.set i x).drop i = x :: xs.drop (i+1) := by
  rw [List.drop_eq_getElem_cons (by simpa using valid)]
  simp [List.drop_set]

/-- The next section to change, and what a change does to the slice. -/
def put {T : Type} (i : Nat) (it : core.slice.iter.IterMut T) (y : Option T) : core.slice.iter.IterMut T :=
  y.elim it fun y => {it with slice := it.slice.setAtNat i y}

theorem next_mut {T : Type} (s : Slice T) (i : Nat) : core.slice.iter.IteratorIterMut.next ⟨s,i⟩ =
    match s.val[i]? with
    | some x => ok (some x,⟨s,i+1⟩,put i)
    | none => ok (none,⟨s,i⟩,fun it _ => it) := by
  unfold core.slice.iter.IteratorIterMut.next
  by_cases lt : i < s.val.length
  · rw [List.getElem?_eq_getElem lt]
    rw [dite_eq_left (show i < s.len.val by simpa using lt)]
    refine congrArg ok (Prod.ext rfl (Prod.ext rfl ?_))
    funext it y
    cases y <;> rfl
  · rw [List.getElem?_eq_none (by omega)]
    rw [dite_eq_right (show ¬i < s.len.val by simpa using lt)]

/-- Writes to the next element and those behind it go behind `done` in what `back` returns. -/
def Ahead {T : Type} (back : core.slice.iter.IterMut T → core.slice.iter.IterMut T) (i len : Nat) (done : List T) : Prop :=
  ∀ t : core.slice.iter.IterMut T, t.slice.val.length = len → (back t).slice.val = done ++ t.slice.val.drop i

theorem Ahead.start {T : Type} (len : Nat) : Ahead (fun x : core.slice.iter.IterMut T => x) 0 len [] := by simp [Ahead]

theorem Ahead.more {T : Type} {back : core.slice.iter.IterMut T → core.slice.iter.IterMut T} {i len : Nat} {done : List T} (h : Ahead back i len done) (lt : i < len) (y : T) :
    Ahead (fun t => back (put i t (some y))) (i+1) len (done ++ [y]) := by
  intro t e
  change (back (put i t (some y))).slice.val = _
  rw [h _ (by simpa [put,Slice.setAtNat] using e)]
  simp [put,Slice.setAtNat,drop_set _ _ _ (e ▸ lt)]

/-- A loop that changes one element after another by `R`, and may fail in between. -/
theorem each {T ε : Type} (s : Slice T) (R : T → T → Prop)
    {body : core.slice.iter.IterMut T × (core.slice.iter.IterMut T → core.slice.iter.IterMut T) →
      Result (ControlFlow (core.slice.iter.IterMut T × (core.slice.iter.IterMut T → core.slice.iter.IterMut T)) (core.result.Result Unit ε × core.slice.iter.IterMut T))}
    (step : ∀ i back, Gives (body (⟨s,i⟩,back)) fun r => match r with
      | cont y => ∃ a b, s.val[i]? = some a ∧ R a b ∧ y = (⟨s,i+1⟩,fun t => back (put i t (some b)))
      | done r => r.1 = .Ok () → s.val.length ≤ i ∧ r.2 = back ⟨s,i⟩) :
    Gives (loop body (⟨s,0⟩,fun x => x)) fun r => r.1 = .Ok () → List.Forall₂ R s.val r.2.slice.val := by
  refine Gives.loops (fun x => x.1.slice = s ∧ ∃ out, List.Forall₂ R (s.val.take x.1.i) out ∧ Ahead x.2 x.1.i s.val.length out) ?_ ⟨rfl,[],by simp,Ahead.start _⟩
  rintro ⟨⟨s',i⟩,back⟩ ⟨rfl,out,made,returns⟩
  refine (step i back).imp ?_
  intro r h
  cases r with
  | cont y =>
    obtain ⟨a,b,here,rel,rfl⟩ := h
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    refine ⟨rfl,out ++ [b],?_,returns.more lt b⟩
    dsimp only
    rw [List.take_succ_eq_append_getElem lt,at_]
    exact List.rel_append made (.cons rel .nil)
  | done r =>
    intro fine
    obtain ⟨past,e⟩ := h fine
    rw [e,returns ⟨s',i⟩ rfl]
    dsimp only at made ⊢
    rw [List.take_of_length_le past] at made
    rw [List.drop_eq_nil_of_le past,List.append_nil]
    exact made

/-- A loop that changes each element by `R`, and never gives up. -/
theorem each_all {T : Type} (s : Slice T) (R : T → T → Prop)
    {body : core.slice.iter.IterMut T × (core.slice.iter.IterMut T → core.slice.iter.IterMut T) →
      Result (ControlFlow (core.slice.iter.IterMut T × (core.slice.iter.IterMut T → core.slice.iter.IterMut T)) (core.slice.iter.IterMut T))}
    (step : ∀ i back, Gives (body (⟨s,i⟩,back)) fun r => match r with
      | cont y => ∃ a b, s.val[i]? = some a ∧ R a b ∧ y = (⟨s,i+1⟩,fun t => back (put i t (some b)))
      | done r => s.val.length ≤ i ∧ r = back ⟨s,i⟩) :
    Gives (loop body (⟨s,0⟩,fun x => x)) fun r => List.Forall₂ R s.val r.slice.val := by
  refine Gives.loops (fun x => x.1.slice = s ∧ ∃ out, List.Forall₂ R (s.val.take x.1.i) out ∧ Ahead x.2 x.1.i s.val.length out) ?_ ⟨rfl,[],by simp,Ahead.start _⟩
  rintro ⟨⟨s',i⟩,back⟩ ⟨rfl,out,made,returns⟩
  refine (step i back).imp ?_
  intro r h
  cases r with
  | cont y =>
    obtain ⟨a,b,here,rel,rfl⟩ := h
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    refine ⟨rfl,out ++ [b],?_,returns.more lt b⟩
    dsimp only
    rw [List.take_succ_eq_append_getElem lt,at_]
    exact List.rel_append made (.cons rel .nil)
  | done r =>
    obtain ⟨past,e⟩ := h
    subst e
    dsimp only at made ⊢
    rw [returns ⟨s',i⟩ rfl]
    rw [List.take_of_length_le past] at made
    rw [List.drop_eq_nil_of_le past,List.append_nil]
    exact made

end EachMut
