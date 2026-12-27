import DriverIndexedBodiesStd

/-! Successful calls to the two iterator adapters at the types used by
materialize_pre_indexed. Both proofs run the actual IntoIter of the Vec. -/
open Aeneas Aeneas.Std Result alloc.vec
open core.iter.traits.iterator core.iter.traits.collect
namespace DriverIndexedBodiesStd

variable {A B I F E : Type}

private theorem unzipLoop {it : Iterator I (A × B)} {i : I} {xs : List (A × B)}
    (h : it.Yields i xs) (l : Vec A) (r : Vec B)
    (hl : l.val.length + xs.length ≤ Usize.max) (hr : r.val.length + xs.length ≤ Usize.max) :
    loop (unzipStep it (ExtendVec A) (ExtendVec B)) (i,l,r) =
      ok (Vec.from (l.val ++ xs.map Prod.fst) (by simpa using hl),
          Vec.from (r.val ++ xs.map Prod.snd) (by simpa using hr)) := by
  induction h generalizing l r with
  | nil stop =>
    rw [loop.eq_def]
    simp [unzipStep, stop]
  | @cons i j x xs step _ ih =>
    obtain ⟨a,b⟩ := x
    simp only [List.length_cons] at hl hr
    have left := Vec.push_spec l a (by omega)
    have right := Vec.push_spec r b (by omega)
    cases h₁ : l.push a <;> rw [h₁] at left <;> simp at left
    cases h₂ : r.push b <;> rw [h₂] at right <;> simp at right
    rename_i l' r'
    have tail := ih l' r' (by simp [left]; omega) (by simp [right]; omega)
    rw [loop.eq_def]
    simpa [unzipStep, step, Vec.extend_one, h₁, h₂, left, right] using tail

theorem unzip_vec (v : Vec (A × B)) :
    unzip (IteratorVecIntoIter (A × B)) ⟨Vec.Insts.CoreDefaultDefault.default A⟩ (ExtendVec A)
      ⟨Vec.Insts.CoreDefaultDefault.default B⟩ (ExtendVec B) (IteratorVecIntoIter (A × B)) v =
      ok (Vec.from (v.val.map Prod.fst) (by simp),
          Vec.from (v.val.map Prod.snd) (by simp)) := by
  have h := unzipLoop (Iterator.Yields.ofVec v) (Vec.new A) (Vec.new B)
    (by simp) (by simp)
  simpa [unzip, Vec.Insts.CoreDefaultDefault.default] using h

private theorem collectLoop {it : Iterator I (core.result.Result B E)} {i : I}
    (xs : List B) (h : it.Yields i (xs.map core.result.Result.Ok)) (acc : List B) :
    loop (collectStep it) (i,acc) = ok (.Ok (acc.reverse ++ xs)) := by
  induction xs generalizing i acc with
  | nil =>
    cases h with
    | nil stop =>
      rw [loop.eq_def]
      simp [collectStep, stop]
  | cons x xs ih =>
    cases h with
    | cons step rest =>
      rw [loop.eq_def]
      simpa [collectStep, step] using ih rest (x :: acc)

private theorem yieldList (xs : List B) : (listIter B).iteratorInst.Yields xs xs := by
  induction xs with
  | nil => exact .nil (t := []) rfl
  | cons x xs ih => exact .cons rfl ih

/-- It suffices to check the callback on the embedded inputs, e.g. Work::Eager. -/
theorem collect_vec (fn : core.ops.function.FnMut F A (core.result.Result B E))
    (f : F) (g : B → A) (v : Vec B)
    (call : ∀ x, fn.call_mut f (g x) = ok (.Ok x, f)) :
    collectResult (FromIteratorVec B) (IntoIterator.Blanket (IteratorMap (IteratorVecIntoIter A) fn))
      ⟨Vec.from (v.val.map g) (by simp), f⟩ = ok (.Ok v) := by
  let src := Vec.from (v.val.map g) (by simp)
  have run : (IteratorMap (IteratorVecIntoIter A) fn).Yields ⟨src,f⟩ (v.val.map core.result.Result.Ok) := by
    have base := Iterator.Yields.ofVec src
    rw [show src.val = v.val.map g by simp [src]] at base
    generalize v.val = xs at base ⊢
    generalize (show into_iter.IntoIter A from src) = i at base ⊢
    induction xs generalizing i with
    | nil =>
      cases base with
      | @nil i j stop =>
        refine .nil (t := ⟨j,f⟩) ?_
        change into_iter.IteratorIntoIter.next i = _ at stop
        simp [core.iter.adapters.map.Map.next, stop]
    | cons x xs ih =>
      cases base with
      | cons step rest =>
        refine .cons ?_ (ih _ rest)
        change into_iter.IteratorIntoIter.next _ = _ at step
        simp [core.iter.adapters.map.Map.next, step, call]
  have ordered := collectLoop _ run []
  have replay := (yieldList v.val).contents []
  simp only [collectResult, IntoIterator.Blanket.into_iter, bind_ok]
  rw [ordered]
  simp only [bind_ok, List.reverse_nil,
    List.nil_append, FromIteratorVec.from_iter]
  simp [listIter] at replay ⊢
  simp [replay, v.property]

#print axioms unzip_vec
#print axioms collect_vec

end DriverIndexedBodiesStd
