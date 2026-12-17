import Aeneas

/-! Collecting a filtered vector when the callback preserves its captured state. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace Relr.Extracted.Reader
open core.iter.traits.iterator core.iter.adapters.filter_map alloc.vec

variable {T U F : Type} (fnMut : core.ops.function.FnMut F T (Option U))
  (f : F) (g : T → Option U)
  (run : ∀ x, fnMut.call_mut f x ⦃ r => r = (g x, f) ⦄)

private abbrev adapter := IteratorFilterMap (IteratorVecIntoIter T) fnMut

include run in
private theorem gather (v : Vec T) (acc : List U) (xs : List T) (eq : v.val = xs) :
    FromIteratorVec.iterToList (adapter fnMut) ⟨v, f⟩ acc
      ⦃ ys => ys = acc.reverse ++ xs.filterMap g ⦄ := by
  induction xs generalizing v acc with
  | nil =>
    have stop : alloc.vec.into_iter.IteratorIntoIter.next (T := T) v = ok (none, v) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> rename_i he <;> simp_all [alloc.vec.into_iter.IntoIter]
    rw [FromIteratorVec.iterToList.eq_1]
    simp only [adapter, IteratorFilterMap, FilterMap.next]
    rw [loop.eq_1]
    simp [stop, alloc.vec.into_iter.IntoIter]
  | cons x xs ih =>
    have small := v.property
    rw [eq, List.length_cons] at small
    let tail := Vec.from xs (by omega)
    have next : alloc.vec.into_iter.IteratorIntoIter.next (T := T) v = ok (some x, tail) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> rename_i he <;> simp_all [alloc.vec.into_iter.IntoIter, tail]
    rw [FromIteratorVec.iterToList.eq_1]
    simp only [adapter, IteratorFilterMap, FilterMap.next]
    rw [loop.eq_1]
    simp [next, alloc.vec.into_iter.IntoIter]
    apply WP.spec_bind (run x)
    rintro _ rfl
    cases h : g x with
    | none =>
      have rest := ih tail acc (by simp [tail])
      rw [FromIteratorVec.iterToList.eq_1] at rest
      simpa [h, IteratorFilterMap, alloc.vec.into_iter.IntoIter, adapter, FilterMap.next] using rest
    | some y =>
      simpa [h, IteratorFilterMap, alloc.vec.into_iter.IntoIter, adapter] using ih tail (y :: acc) (by simp [tail])

include run in
theorem collectFilterMap (v : Vec T) :
    Iterator.collect.default (adapter fnMut) (core.iter.traits.collect.FromIteratorVec U)
      ⟨v, f⟩ ⦃ ys => ys.val = v.val.filterMap g ⦄ := by
  simp only [Iterator.collect.default, FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok]
  apply WP.spec_bind (gather fnMut f g run v [] v.val rfl)
  rintro _ rfl
  have room := (List.length_filterMap_le g v.val).trans v.property
  simp [room]

end Relr.Extracted.Reader
