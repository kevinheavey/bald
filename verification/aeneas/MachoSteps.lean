import LoopInverse

/-! Steps of translated Rust that has returned: iterators, `push` and comparisons of tuples. -/
open Aeneas Aeneas.Std Result
open LoopInverse (step got)
open core.iter.traits.iterator
namespace MachoSteps

/-- What a slice iterator gives. -/
theorem next_is {α : Type} {it it' : core.slice.iter.Iter α} {o : Option α} (run : core.slice.iter.IteratorSliceIter.next it = ok (o,it')) :
    (o = none ∧ it.slice.val.length ≤ it.i) ∨ ∃ x, o = some x ∧ it.slice.val[it.i]? = some x ∧ it'.slice = it.slice ∧ it'.i = it.i+1 := by
  unfold core.slice.iter.IteratorSliceIter.next at run
  split at run
  · rename_i less
    obtain ⟨rfl,rfl⟩ : _ = o ∧ _ = it' := by simpa using got run
    exact .inr ⟨_,rfl,List.getElem?_eq_getElem _,rfl,rfl⟩
  · rename_i past
    obtain ⟨rfl,_⟩ : _ = o ∧ _ = it' := by simpa using got run
    exact .inl ⟨rfl,Nat.le_of_not_lt past⟩

/-- The same with the number of each element. -/
theorem numbered_is {α : Type} {it it' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α)} {o : Option (Std.Usize × α)}
    (run : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) it = ok (o,it')) :
    (o = none ∧ it.iter.slice.val.length ≤ it.iter.i) ∨ ∃ x, o = some (it.count,x) ∧ it.iter.slice.val[it.iter.i]? = some x ∧ it'.iter.slice = it.iter.slice ∧
      it'.iter.i = it.iter.i+1 ∧ it'.count.val = it.count.val+1 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at run
  obtain ⟨⟨x,rest⟩,next,run1⟩ := step run
  rcases next_is next with ⟨rfl,past⟩ | ⟨a,rfl,a_,sl,i⟩
  · obtain ⟨rfl,_⟩ : none = o ∧ _ = it' := by simpa using got run1
    exact .inl ⟨rfl,past⟩
  · obtain ⟨n,n_,run2⟩ := step run1
    obtain ⟨rfl,rfl⟩ : _ = o ∧ _ = it' := by simpa using got run2
    have := UScalar.add_equiv it.count 1#usize
    rw [show (it.count + 1#usize : Result Std.Usize) = ok n from n_] at this
    exact .inr ⟨a,rfl,a_,sl,i,this.2.1⟩

/-- What a range of numbers gives. -/
theorem number_is {r r' : core.ops.range.Range Std.Usize} {o} (run : core.iter.range.IteratorRange.next core.iter.range.StepUsize r = ok (o,r')) :
    (o = none ∧ r.end.val ≤ r.start.val) ∨ (o = some r.start ∧ r.start.val < r.end.val ∧ r'.start.val = r.start.val+1 ∧ r'.end = r.end) := by
  by_cases less : r.start.val < r.end.val
  · obtain ⟨n,n_,run'⟩ := LoopRounds.number r.start r.end less
    have := got (run'.symm.trans run)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj this
    exact .inr ⟨rfl,less,n_,rfl⟩
  · have := got ((LoopRounds.noNumber r.start r.end less).symm.trans run)
    obtain ⟨rfl,_⟩ := Prod.mk.inj this
    exact .inl ⟨rfl,by omega⟩

theorem pushed {α} {v w : alloc.vec.Vec α} {x : α} (run : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · rw [← got run]; simp
  · simp at run

/-- What `collect` puts into a vector. -/
theorem collected {T I : Type} {it : Iterator I T} {i : I} {v} (run : Iterator.collect.default it (core.iter.traits.collect.FromIteratorVec T) i = ok v) :
    alloc.vec.FromIteratorVec.iterToList it i [] = ok v.val := by
  simp only [Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok] at run
  obtain ⟨l,l_,last_⟩ := step run
  split at last_
  · rw [← got last_,l_]; simp
  · simp at last_

/-- Borrowing a vector to change it as a slice. -/
theorem lent {α : Type} {v : alloc.vec.Vec α} {m : Slice α} {back} (run : lift (alloc.vec.Vec.deref_mut v) = ok (m,back)) : m.val = v.val ∧ ∀ s, (back s).val = s.val := by
  have run := got run
  unfold alloc.vec.Vec.deref_mut at run
  obtain ⟨rfl,rfl⟩ : _ = m ∧ _ = back := by simpa using run
  exact ⟨rfl,fun s => rfl⟩

/-- Two lists that agree do so at each place. -/
theorem both_at {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) : ∀ {i : Nat} {a b}, l[i]? = some a → m[i]? = some b → R a b := by
  induction h with
  | nil => simp
  | cons r _ ih =>
    intro i a b a_ b_
    cases i with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at a_ b_; rw [← a_,← b_]; exact r
    | succ i => exact ih a_ b_

/-- They still agree if one changes, and the new element does. -/
theorem both_set {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) : ∀ {i : Nat} {b}, (∀ a, l[i]? = some a → R a b) → List.Forall₂ R l (m.set i b) := by
  induction h with
  | nil => simp
  | cons r rest ih =>
    intro i b new
    cases i with
    | zero => exact .cons (new _ rfl) rest
    | succ i => exact .cons r (ih fun a a_ => new a a_)

end MachoSteps
