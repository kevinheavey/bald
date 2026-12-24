import IteratorIndex
import PartialLoop
import Straight

/-! A loop over a known list of elements: what its result satisfies, if it returns. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator (Iterator)
open PartialLoop (Gives)
namespace YieldLoop

/-- A loop over what an iterator yields. `inv` is about the elements before, and `mk` puts the state together. -/
theorem ordered {I T A α β : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs)
    {body : α → Result (ControlFlow α β)} (mk : I → A → α) (inv : List T → A → Prop) {post : β → Prop}
    (more : ∀ i j x a before rest, it.next i = ok (some x,j) → before ++ x :: rest = xs → inv before a →
      Gives (body (mk i a)) fun r => match r with | cont y => ∃ b, y = mk j b ∧ inv (before ++ [x]) b | done y => post y)
    (stop : ∀ i j a, it.next i = ok (none,j) → inv xs a → Gives (body (mk i a)) fun r =>
      match r with | cont _ => False | done y => post y) {a : A} (start : inv [] a) : Gives (loop body (mk i a)) post := by
  suffices ∀ ys before a, it.Yields i ys → before ++ ys = xs → inv before a → Gives (loop body (mk i a)) post from
    this xs [] a h rfl start
  clear start a h
  intro ys before a h
  induction h generalizing before a with
  | nil last =>
    intro whole here
    rw [loop.eq_def]
    refine Gives.step fun r ran => ?_
    have := stop _ _ _ last (by simpa [← whole] using here) r ran
    cases r with
    | cont y => exact this.elim
    | done y => exact Gives.ret this
  | @cons s t x ys step _ ih =>
    intro whole here
    rw [loop.eq_def]
    refine Gives.step fun r ran => ?_
    have next := more _ _ _ _ _ _ step whole here r ran
    cases r with
    | cont y =>
      obtain ⟨b,rfl,there⟩ := next
      exact ih (before ++ [x]) b (by simpa using whole) there
    | done y => exact Gives.ret next

/-- The same if the order does not matter. -/
theorem along {I T A α β : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs)
    {body : α → Result (ControlFlow α β)} (mk : I → A → α) (inv : List T → A → Prop) {post : β → Prop}
    (more : ∀ i j x a before, it.next i = ok (some x,j) → x ∈ xs → inv before a → Gives (body (mk i a)) fun r =>
      match r with | cont y => ∃ b, y = mk j b ∧ inv (before ++ [x]) b | done y => post y)
    (stop : ∀ i j a, it.next i = ok (none,j) → inv xs a → Gives (body (mk i a)) fun r =>
      match r with | cont _ => False | done y => post y) {a : A} (start : inv [] a) : Gives (loop body (mk i a)) post :=
  ordered h mk inv (fun i j x a before rest n whole => more i j x a before n (by simp [← whole])) stop start

/-- The elements of a slice with their positions. -/
theorem numbered {α : Type} (s : Slice α) : ∃ xs : List (Std.Usize × α),
    (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter α)).Yields ⟨⟨s,0⟩,0#usize⟩ xs ∧
      xs.map (·.2) = s.val ∧ ∀ p ∈ xs, s.val[p.1.val]? = some p.2 := by
  suffices ∀ (ys : List α) (i : Std.Usize), s.val.drop i.val = ys → ∃ xs : List (Std.Usize × α),
      (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter α)).Yields ⟨⟨s,i.val⟩,i⟩ xs ∧
        xs.map (·.2) = ys ∧ ∀ p ∈ xs, s.val[p.1.val]? = some p.2 from this s.val 0#usize (by simp)
  intro ys
  induction ys with
  | nil => exact fun i rest => ⟨[],.nil (Relr.Dynamic.Extracted.stop s i rest),rfl,by simp⟩
  | cons y ys ih =>
    intro i rest
    obtain ⟨j,_,_,step,tail,_⟩ := Relr.Dynamic.Extracted.stepEnum s i y ys rest
    obtain ⟨xs,yields,are,places⟩ := ih j tail
    refine ⟨(i,y) :: xs,.cons step yields,by simp [are],?_⟩
    simp only [List.forall_mem_cons]
    exact ⟨by rw [← List.head?_drop,rest]; rfl,places⟩

/-- The position of an element is the number of those before it. -/
theorem numbered_at {α : Type} (s : Slice α) : ∃ xs : List (Std.Usize × α),
    (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter α)).Yields ⟨⟨s,0⟩,0#usize⟩ xs ∧
      xs.map (·.2) = s.val ∧ ∀ before p rest, before ++ p :: rest = xs → p.1.val = before.length := by
  suffices ∀ (ys : List α) (i : Std.Usize), s.val.drop i.val = ys → ∃ xs : List (Std.Usize × α),
      (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter α)).Yields ⟨⟨s,i.val⟩,i⟩ xs ∧
        xs.map (·.2) = ys ∧ ∀ before p rest, before ++ p :: rest = xs → p.1.val = i.val + before.length by
    simpa using this s.val 0#usize (by simp)
  intro ys
  induction ys with
  | nil => exact fun i rest => ⟨[],.nil (Relr.Dynamic.Extracted.stop s i rest),rfl,by simp⟩
  | cons y ys ih =>
    intro i rest
    obtain ⟨j,_,at_,step,tail,_⟩ := Relr.Dynamic.Extracted.stepEnum s i y ys rest
    obtain ⟨xs,yields,are,places⟩ := ih j tail
    refine ⟨(i,y) :: xs,.cons step yields,by simp [are],fun before p rest whole => ?_⟩
    cases before with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at whole
      simp [whole.1]
    | cons q before =>
      simp only [List.cons_append,List.cons.injEq] at whole
      rw [places before p rest whole.2,at_,List.length_cons]; omega

/-- A vector of copies. -/
theorem filled {α : Type} (clone : core.clone.Clone α) (x : α) (n : Std.Usize) (copy : ∀ x, clone.clone x = ok x) :
    Gives (alloc.vec.from_elem_global clone x n) fun v => v.val = List.replicate n.val x := by
  intro v ran
  obtain ⟨u,run,val,_⟩ := Straight.result (alloc.vec.from_elem_global_spec clone x n (copy x))
  rw [ran] at run
  obtain rfl : v = u := by simpa using run
  exact val

theorem same_value {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-- Extending a vector appends what the iterator yields. -/
theorem extended_by {α I J : Type} {into : core.iter.traits.collect.IntoIterator I α J} {extra : I} {i : J} {xs : List α}
    (h : into.iteratorInst.Yields i xs) (v : alloc.vec.Vec α) (start : into.into_iter extra = ok i) :
    Gives (alloc.vec.Vec.extend into v extra) fun u => u.val = v.val ++ xs := by
  unfold alloc.vec.Vec.extend
  simp only [start,bind_ok]
  refine along h (fun i (u : alloc.vec.Vec α) => (u,i)) (fun before u => u.val = v.val ++ before) ?_ ?_ (by simp)
  · intro i j x u before next _ here
    unfold alloc.vec.Vec.extendStep
    show Gives (into.iteratorInst.next i >>= _) _
    rw [Straight.pass next]
    refine Gives.step fun u' add => Gives.ret ⟨u',rfl,?_⟩
    rw [show u'.val = _ from PartialLoop.pushed _ add,here,List.append_assoc]
  · intro i j u next here
    unfold alloc.vec.Vec.extendStep
    show Gives (into.iteratorInst.next i >>= _) _
    rw [Straight.pass next]
    exact Gives.ret here

theorem extended {α : Type} (v w : alloc.vec.Vec α) :
    Gives (alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec α) v w) fun u => u.val = v.val ++ w.val :=
  extended_by (core.iter.traits.iterator.Iterator.Yields.ofVec w) v rfl

section flat
variable {I J A B U F : Type} {it : Iterator I A} {into : core.iter.traits.collect.IntoIterator U B J}
  {fn : core.ops.function.FnMut F A U}

private theorem inner {o : Option I} {f : F} {j : J} {ys zs : List B} (h : into.iteratorInst.Yields j ys)
    (rest : (core.iter.traits.iterator.IteratorFlatMap it into fn).Yields ⟨o,f,none⟩ zs) :
    (core.iter.traits.iterator.IteratorFlatMap it into fn).Yields ⟨o,f,some j⟩ (ys ++ zs) := by
  induction h with
  | nil stop => exact rest.same (core.iter.adapters.flatten.FlatMap.skipEmpty it into fn _ _ _ _ stop)
  | cons step _ ih => exact .cons (core.iter.adapters.flatten.FlatMap.yieldItem it into fn _ _ _ _ _ step) ih

/-- `flat_map` concatenates what each item's iterator yields. -/
theorem flatMap (R : A → List B → Prop) (f : F) {i : I} {xs : List A} (h : it.Yields i xs)
    (each : ∀ x ∈ xs, ∃ u j ys, fn.call_mut f x = ok (u,f) ∧ into.into_iter u = ok j ∧
      into.iteratorInst.Yields j ys ∧ R x ys) :
    ∃ yss, List.Forall₂ R xs yss ∧ (core.iter.traits.iterator.IteratorFlatMap it into fn).Yields ⟨some i,f,none⟩ yss.flatten := by
  induction h with
  | nil stop => exact ⟨[],.nil,.nil (core.iter.adapters.flatten.FlatMap.finish it into fn _ _ _ stop)⟩
  | cons step _ ih =>
    obtain ⟨u,j,ys,call,start,yields,r⟩ := each _ List.mem_cons_self
    obtain ⟨yss,all,rest⟩ := ih fun x m => each x (List.mem_cons_of_mem _ m)
    exact ⟨ys :: yss,.cons r all,
      (inner yields rest).same (core.iter.adapters.flatten.FlatMap.mapNext it into fn _ _ _ _ _ _ _ step call start)⟩
end flat

end YieldLoop
