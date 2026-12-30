import ParseRun

/-! What a `map` and `collect` that returned has called, on one thread. -/
open Aeneas Aeneas.Std Result
namespace CollectRuns

/-- The next step of `h`, which ended. -/
local macro "unbind " h:ident " with " x:rcasesPat ", " hx:ident : tactic => `(tactic| (
  have rest := ParseRun.bind_ok.mp $h
  clear $h
  obtain ⟨$x, $hx, $h⟩ := rest))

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
    rw [stop, Std.bind_ok] at h1
    cases ParseRun.same h1
    cases ParseRun.same run
    exact ⟨[], by simp, .nil⟩
  | cons next_ _ ih =>
    intro acc out run
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    unbind run with ⟨o, j⟩, h1
    change core.iter.adapters.map.Map.next _ _ _ = _ at h1
    unfold core.iter.adapters.map.Map.next at h1
    dsimp only at h1
    rw [next_, Std.bind_ok] at h1
    simp only [uncurry_apply_pair] at h1
    unbind h1 with ⟨y, f'⟩, h3
    cases keeps _ _ _ h3
    cases ParseRun.same h1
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
  cases ParseRun.same h3
  unbind run with list, h4
  split at run
  rotate_left
  · simp at run
  cases ParseRun.same run
  obtain ⟨ys, rfl, all⟩ := listed f keeps yields h4
  simpa using all
end CollectRuns
