import ParseRun

/-! Runs of a loop over a slice. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace ParseRun

/-- To prove something about the result of a loop, keep an invariant while
some number goes down. -/
theorem loop_ok {α β : Type} {body : α → Result (ControlFlow α β)} (Inv : α → Prop) (left : α → Nat) (Post : β → Prop)
    (goes : ∀ x y, Inv x → body x = ok (.cont y) → Inv y ∧ left y < left x)
    (stops : ∀ x z, Inv x → body x = ok (.done z) → Post z) :
    ∀ x z, Inv x → loop body x = ok z → Post z := by
  intro x
  induction h : left x using Nat.strongRecOn generalizing x with
  | _ n ih =>
    intro z inv run
    rw [loop] at run
    peel run with r step
    cases r with
    | cont y =>
      obtain ⟨inv,less⟩ := goes x y inv step
      exact ih _ (h ▸ less) y rfl z inv run
    | done y =>
      obtain rfl := same run
      exact stops x _ inv step

/-- An iterator over a slice and its positions, before position `k`. -/
def Before {T : Type} (l : Slice T) (k : Nat) (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)) : Prop :=
  it.iter = ⟨l,k⟩ ∧ it.count.val = k

theorem next_ok {T : Type} {l : Slice T} {k it o it'} (at_ : Before l k it)
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it = ok (o,it')) :
    (o = none ∧ l.val.length ≤ k) ∨ ∃ i x, o = some (i,x) ∧ i.val = k ∧ l.val[k]? = some x ∧ Before l (k+1) it' := by
  obtain ⟨iter,count⟩ := at_
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at h
  simp only [core.slice.iter.IteratorSliceIter.next,iter] at h
  by_cases lt : k < l.val.length
  · simp only [show k < l.len.val from lt,_root_.dite_true] at h
    replace h := bind_ok.mp h
    obtain ⟨r,first,h⟩ := h
    cases same first
    peel h with n sum
    cases same h
    exact .inr ⟨_,_,rfl,count,List.getElem?_eq_getElem lt,rfl,by dsimp only; rw [plus sum,count]; rfl⟩
  · simp only [show ¬k < l.len.val from lt,_root_.dite_false] at h
    replace h := bind_ok.mp h
    obtain ⟨r,first,h⟩ := h
    cases same first
    cases same h
    exact .inl ⟨rfl,by omega⟩

/-- The same without positions. -/
theorem take_ok {T : Type} {it it' : core.slice.iter.Iter T} {o} (h : core.slice.iter.IteratorSliceIter.next it = ok (o,it')) :
    (o = none ∧ it.slice.val.length ≤ it.i) ∨
      ∃ x, o = some x ∧ it.slice.val[it.i]? = some x ∧ it' = ⟨it.slice,it.i+1⟩ := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  by_cases lt : it.i < it.slice.val.length
  · simp only [show it.i < it.slice.len.val from lt,_root_.dite_true] at h
    cases same h
    exact .inr ⟨_,rfl,List.getElem?_eq_getElem lt,rfl⟩
  · simp only [show ¬it.i < it.slice.len.val from lt,_root_.dite_false] at h
    cases same h
    exact .inl ⟨rfl,by omega⟩

/-- One step over a range of numbers. -/
theorem range_ok {it it' : core.ops.range.Range Std.Usize} {o}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (o,it')) :
    (o = none ∧ it.end.val ≤ it.start.val) ∨
      (o = some it.start ∧ it.start.val < it.end.val ∧ it'.end = it.end ∧ it'.start.val = it.start.val + 1) := by
  by_cases lt : it.start.val < it.end.val
  · have spec := core.iter.range.IteratorRange.next_Usize_some_spec it lt
    rw [h] at spec
    simp only [WP.spec_ok] at spec
    exact .inr ⟨spec.1,lt,spec.2.2,spec.2.1⟩
  · have spec := core.iter.range.IteratorRange.next_Usize_none_spec it (by omega)
    rw [h] at spec
    simp only [WP.spec_ok] at spec
    exact .inl ⟨spec.1,by omega⟩

theorem index_ok {T : Type} {n : Std.Usize} {a : Std.Array T n} {i : Std.Usize} {x} (h : Array.index_usize a i = ok x) :
    a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i eq
    cases same h
    simpa using eq

theorem update_ok {T : Type} {n : Std.Usize} {a b : Std.Array T n} {i : Std.Usize} {x} (h : Array.update a i x = ok b) :
    i.val < a.val.length ∧ b.val = a.val.set i.val x := by
  unfold Array.update at h
  split at h
  · simp at h
  · rename_i eq
    cases same h
    exact ⟨(List.getElem?_eq_some_iff.mp (by simpa using eq)).1,by simp⟩

theorem slot_ok {T : Type} {a b : Slice T} {i : Std.Usize} {x} (h : Slice.update a i x = ok b) :
    i.val < a.val.length ∧ b.val = a.val.set i.val x := by
  unfold Slice.update at h
  split at h
  · simp at h
  · rename_i eq
    cases same h
    exact ⟨(List.getElem?_eq_some_iff.mp eq).1,by simp⟩

/-- A sum that fits, with or without overflow checks. -/
theorem wrapped32 {a b c : Std.U32} (h : lift (core.num.U32.wrapping_add a b) = ok c) (fits : a.val + b.val < 2^32) :
    c.val = a.val + b.val := by
  rw [← same h]
  simp only [core.num.U32.wrapping_add,UScalar.wrapping_add_val_eq,UScalar.size_def]
  exact Nat.mod_eq_of_lt fits

/-- The same in one step for both modes. -/
macro "sum32 " h:ident " using " b:term : tactic =>
  `(tactic| first | exact ParseRun.plus $h | exact ParseRun.wrapped32 $h $b)

theorem minus {a b c : Std.Usize} (h : a - b = ok c) : c.val = a.val - b.val := by
  have total := UScalar.sub_equiv a b
  rw [h] at total
  simp at total
  omega

theorem wrapped_minus {a b c : Std.Usize} (h : lift (Std.Usize.wrapping_sub a b) = ok c) (le : b.val ≤ a.val) :
    c.val = a.val - b.val := by
  have high := a.hBounds
  rw [← same h]
  simp only [Std.Usize.wrapping_sub,UScalar.wrapping_sub_val_eq,UScalar.size_def]
  rw [show a.val + (2^UScalarTy.Usize.numBits - b.val) = (a.val - b.val) + 2^UScalarTy.Usize.numBits by omega,Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- A difference in one step for both modes. -/
macro "diff " h:ident " using " b:term : tactic =>
  `(tactic| first | exact ParseRun.minus $h | exact ParseRun.wrapped_minus $h $b)

/-- An entry of a list after a write. -/
theorem put {T : Type} {l : List T} {i j : Nat} {x : T} (h : i < l.length) :
    (l.set i x)[j]? = if i = j then some x else l[j]? := by
  rw [List.getElem?_set]; split <;> simp_all

end ParseRun
