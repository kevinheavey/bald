import WasmRun
import ParLaws

/-! What a `map` and `collect` that returned has called, on one thread or on several. -/
open Aeneas Aeneas.Std Result
namespace CollectRuns
open WasmRun

/-- `each` has a result only if every call has one. -/
theorem each_all {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → List.Forall₂ (fun x y => f x = ok y) xs ys
  | [], ys, h => by cases same h; exact .nil
  | x :: xs, ys, h => by
    unfold bald_par.each at h
    unbind h with y, h1
    unbind h with zs, h2
    cases same h
    exact .cons h1 (each_all h2)

/-- `map` before `collect`, if the closure keeps its state. -/
theorem listed {I T R F : Type} {it : core.iter.traits.iterator.Iterator I T} {fn : core.ops.function.FnMut F T R} (f : F)
    (keeps : ∀ x y f', fn.call_mut f x = ok (y, f') → f' = f) {xs : List T} {i : I} (yields : it.Yields i xs) :
    ∀ {acc out : List R}, alloc.vec.FromIteratorVec.iterToList (core.iter.traits.iterator.IteratorMap it fn) ⟨i, f⟩ acc = ok out →
      ∃ ys, out = acc.reverse ++ ys ∧ List.Forall₂ (fun x y => fn.call_mut f x = ok (y, f)) xs ys := by
  induction yields with
  | nil stop =>
    intro acc out run
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    unbind run with ⟨o, j⟩, h1
    change core.iter.adapters.map.Map.next _ _ _ = _ at h1
    unfold core.iter.adapters.map.Map.next at h1
    dsimp only at h1
    rw [stop, bind_ok] at h1
    cases same h1
    cases same run
    exact ⟨[], by simp, .nil⟩
  | cons next_ _ ih =>
    intro acc out run
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    unbind run with ⟨o, j⟩, h1
    change core.iter.adapters.map.Map.next _ _ _ = _ at h1
    unfold core.iter.adapters.map.Map.next at h1
    dsimp only at h1
    rw [next_, bind_ok] at h1
    simp only [uncurry_apply_pair] at h1
    unbind h1 with ⟨y, f'⟩, h3
    cases keeps _ _ _ h3
    cases same h1
    obtain ⟨ys, rfl, all⟩ := ih run
    exact ⟨y :: ys, by simp, .cons h3 all⟩

theorem collected {I T R F : Type} {it : core.iter.traits.iterator.Iterator I T} {fn : core.ops.function.FnMut F T R} {f : F}
    (keeps : ∀ x y f', fn.call_mut f x = ok (y, f') → f' = f) {xs : List T} {i : I} (yields : it.Yields i xs) {out : alloc.vec.Vec R}
    (run : core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorMap it fn) (core.iter.traits.collect.FromIteratorVec R)
      ⟨i, f⟩ = ok out) : List.Forall₂ (fun x y => fn.call_mut f x = ok (y, f)) xs out.val := by
  unfold core.iter.traits.iterator.Iterator.collect.default at run
  change alloc.vec.FromIteratorVec.from_iter _ _ = _ at run
  unfold alloc.vec.FromIteratorVec.from_iter at run
  unbind run with iter, h3
  change (ok _ : Result _) = _ at h3
  cases same h3
  unbind run with list, h4
  split at run
  rotate_left
  · simp at run
  cases same run
  obtain ⟨ys, rfl, all⟩ := listed f keeps yields h4
  simpa using all

/-- One step of a range. -/
theorem range_step {a hi : Std.Usize} {o it} (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a, hi⟩ = ok (o, it)) :
    (a.val < hi.val ∧ o = some a ∧ ∃ n : Std.Usize, it = ⟨n, hi⟩ ∧ n.val = a.val+1) ∨ hi.val ≤ a.val ∧ o = none := by
  by_cases lt : a.val < hi.val
  · have small : a.val < UScalar.max .Usize := by
      have := UScalar.hmax hi
      rw [UScalar.max]
      omega
    simp [core.iter.range.IteratorRange.next, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt,
      core.iter.range.UScalarStep.forward_checked, lt, small] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨lt, rfl, _, rfl, rfl⟩
  · simp [core.iter.range.IteratorRange.next, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, lt] at h
    exact .inr ⟨by omega, h.1.symm⟩

end CollectRuns
