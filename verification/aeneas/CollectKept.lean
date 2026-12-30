import CollectOnce

/-! What a `filter`, `map` and `collect` that returned has called, on one thread. -/
open Aeneas Aeneas.Std Result
namespace CollectKept
open core.iter.traits.iterator

variable {I T R F G : Type} {it : Iterator I T} {test : core.ops.function.FnMut F T Bool} {fn : core.ops.function.FnMut G T R}

/-- The test is called for every item. -/
theorem tested (stays : ∀ f x b f', test.call_mut f x = ok (b, f') → f' = f) (keeps : ∀ g x y g', fn.call_mut g x = ok (y, g') → g' = g)
    {xs : List T} {i : I} (yields : it.Yields i xs) (f : F) (g : G) :
    ∀ {acc out : List R}, alloc.vec.FromIteratorVec.iterToList (IteratorMap (IteratorFilter it test) fn) ⟨⟨i, f⟩, g⟩ acc = ok out →
      ∀ x ∈ xs, ∃ b, test.call_mut f x = ok (b, f) := by
  induction yields with
  | nil => exact fun _ _ m => by cases m
  | @cons s t x xs step _ ih =>
    intro acc out run
    -- The first round of `next`.
    have first : core.iter.adapters.filter.Filter.next it test ⟨s, f⟩ = (do
        let (take, p) ← test.call_mut f x
        if take then ok (some x, ⟨t, p⟩) else core.iter.adapters.filter.Filter.next it test ⟨t, p⟩) := by
      conv => lhs; unfold core.iter.adapters.filter.Filter.next; rw [loop.eq_1]
      simp only [step, Std.bind_ok, uncurry_apply_pair]
      rw [Std.bind_assoc]
      congr 1; funext ⟨b, p⟩
      cases b <;> simp [core.iter.adapters.filter.Filter.next]
    have whole := run
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    obtain ⟨⟨o, j⟩, h1, run⟩ := ParseRun.bind_ok.mp run
    change core.iter.adapters.map.Map.next _ _ _ = _ at h1
    unfold core.iter.adapters.map.Map.next at h1
    obtain ⟨⟨o', j'⟩, h2, h1⟩ := ParseRun.bind_ok.mp h1
    change core.iter.adapters.filter.Filter.next it test ⟨s, f⟩ = _ at h2
    rw [first] at h2
    obtain ⟨⟨b, p⟩, called, h2⟩ := ParseRun.bind_ok.mp h2
    cases stays _ _ _ _ called
    have rest : ∃ acc, alloc.vec.FromIteratorVec.iterToList (IteratorMap (IteratorFilter it test) fn) ⟨⟨t, f⟩, g⟩ acc = ok out := by
      cases b with
      | true =>
        cases ParseRun.same h2
        obtain ⟨⟨y, g'⟩, h3, h1⟩ := ParseRun.bind_ok.mp h1
        cases keeps _ _ _ _ h3
        cases ParseRun.same h1
        exact ⟨_, run⟩
      | false =>
        refine ⟨acc, ?_⟩
        have again : (IteratorMap (IteratorFilter it test) fn).next ⟨⟨s, f⟩, g⟩ = (IteratorMap (IteratorFilter it test) fn).next ⟨⟨t, f⟩, g⟩ := by
          change core.iter.adapters.map.Map.next _ _ _ = core.iter.adapters.map.Map.next _ _ _
          unfold core.iter.adapters.map.Map.next
          change (core.iter.adapters.filter.Filter.next it test ⟨s, f⟩ >>= _) = (core.iter.adapters.filter.Filter.next it test ⟨t, f⟩ >>= _)
          rw [first, called, Std.bind_ok]; rfl
        rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at whole ⊢
        rwa [again] at whole
    obtain ⟨_, rest⟩ := rest
    intro z m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨b, called⟩
    · exact ih rest z m

/-- **What is collected** are the results for the items that pass the test, which is `key` wherever it returns. -/
theorem collected (stays : ∀ f x b f', test.call_mut f x = ok (b, f') → f' = f) (keeps : ∀ g x y g', fn.call_mut g x = ok (y, g') → g' = g)
    {xs : List T} {i : I} (yields : it.Yields i xs) {f : F} {g : G} {out : alloc.vec.Vec R}
    (key : T → Bool) (is : ∀ x b, test.call_mut f x = ok (b, f) → key x = b)
    (run : Iterator.collect.default (IteratorMap (IteratorFilter it test) fn) (core.iter.traits.collect.FromIteratorVec R) ⟨⟨i, f⟩, g⟩ = ok out) :
    List.Forall₂ (fun x y => fn.call_mut g x = ok (y, g)) (xs.filter key) out.val := by
  have calls : ∀ x ∈ xs, test.call_mut f x = ok (key x, f) := by
    have run := run
    unfold Iterator.collect.default at run
    change alloc.vec.FromIteratorVec.from_iter _ _ = _ at run
    unfold alloc.vec.FromIteratorVec.from_iter at run
    obtain ⟨iter, h3, run⟩ := ParseRun.bind_ok.mp run
    change (ok _ : Result _) = _ at h3
    cases ParseRun.same h3
    obtain ⟨list, h4, _⟩ := ParseRun.bind_ok.mp run
    intro x m
    obtain ⟨b, h⟩ := tested stays keeps yields f g h4 x m
    rw [h, is x b h]
  exact CollectRuns.collected (keeps g) (yields.filter test f key calls) run

#print axioms collected
end CollectKept
