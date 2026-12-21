import CliControlCursor

/-! Rust's specialized FilterMap.fold composes the projection and the
accumulator callback before folding the input iterator. Check this body
against the same trace used for the first and last control. -/
open Aeneas Aeneas.Std Result bald_driver_options
open Aeneas.Std.core.iter.traits.iterator
namespace CliControl

private theorem reduce {I T F S : Type} {it : Iterator I T} {i : I} {xs : List T}
    (trace : it.Yields i xs) (f : core.ops.function.FnMut F (S × T) S) (env : F)
    (step : S → T → S) (init : S)
    (call : ∀ x ∈ xs, ∀ s, f.call_mut env (s, x) = ok (step s x, env)) :
    Iterator.fold.default it f i init env = ok (xs.foldl step init) := by
  induction trace generalizing init with
  | nil stop =>
    rw [Iterator.fold.default, loop.eq_def]
    simp [stop]
  | @cons s t x xs next _ ih =>
    specialize ih (step init x) (fun y mem => call y (List.mem_cons_of_mem _ mem))
    unfold Iterator.fold.default at ih ⊢
    rw [loop.eq_def]
    simp [next, call x (by simp) init, ih]

theorem Filtered.fold {F G S : Type} {it : Groups}
    {fn : core.ops.function.FnMut F (Str × Slice Str) (Option Str)}
    {fm : core.iter.adapters.filter_map.FilterMap scan.Options F} {ws : List Str}
    (h : Filtered it fn fm ws) (update : core.ops.function.FnMut G (S × Str) S)
    (env : G) (step : S → Str → S) (init : S)
    (call : ∀ x ∈ ws, ∀ s, update.call_mut env (s, x) = ok (step s x, env)) :
    bald_driver_options.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.fold
      it fn update fm init env = ok (ws.foldl step init) := by
  obtain ⟨gs, select, trace, test, rfl⟩ := h
  rw [List.foldl_filterMap]
  apply reduce trace
  intro g mem s
  simp [bald_driver_options.core.iter.adapters.filter_map.filter_map_fold.closure.Insts.CoreOpsFunctionFnMutPairAcc.call_mut,
    test g mem]
  cases key : select g with
  | none => rfl
  | some x =>
    have keep : x ∈ gs.filterMap select := List.mem_filterMap.mpr ⟨g, mem, key⟩
    simp [call x keep s]


private theorem lastFold (ws : List Str) (s : Option Str) :
    ws.foldl (fun _ w => some w) s = ws.getLast?.or s := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    cases ws with
    | nil => rfl
    | cons v vs => simp [List.getLast?_eq_some_getLast (List.cons_ne_nil v vs)]

theorem Filtered.foldLast {F : Type} {it : Groups}
    {fn : core.ops.function.FnMut F (Str × Slice Str) (Option Str)}
    {fm : core.iter.adapters.filter_map.FilterMap scan.Options F} {ws : List Str}
    (h : Filtered it fn fm ws) :
    bald_driver_options.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.fold
      it fn (Iterator.keepLast Str) fm none () = ok ws.getLast? := by
  rw [h.fold _ _ (fun _ x => some x) _ (fun _ _ _ => rfl), lastFold, Option.or_none]

/-- Rust's default last calls the specialized fold. On these control scans
it agrees with the iterator model based on repeated calls to next. -/
theorem Filtered.last {F : Type} {it : Groups}
    {fn : core.ops.function.FnMut F (Str × Slice Str) (Option Str)}
    {fm : core.iter.adapters.filter_map.FilterMap scan.Options F} {ws : List Str}
    (h : Filtered it fn fm ws) :
    Iterator.last.default (IteratorFilterMap it fn) fm =
      bald_driver_options.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.fold
        it fn (Iterator.keepLast Str) fm none () := by
  exact h.yields.last.trans h.foldLast.symm

end CliControl
