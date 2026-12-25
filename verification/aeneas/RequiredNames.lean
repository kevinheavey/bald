import DsoSelectionPolicy
import LoopRounds

/-! The names given to `--require-defined`. GNU ld prepends each to its list, so a link reports the missing
ones from the last to the first, once for each time that they were given. -/
open Aeneas Aeneas.Std Result
open bald_dso_selection_policy
namespace RequiredNames
variable {σ : Type} [Foreign σ] [Calls σ] {I D W : Type}

/-- `next_back` gives the names `xs` from the last to the first. -/
inductive Backwards (it : core.iter.traits.double_ended.DoubleEndedIterator I Str) : I → List Str → Prop
  | nil {i j} (stop : it.next_back i = ok (none,j)) : Backwards it i []
  | cons {i j x xs} (step : it.next_back i = ok (some x,j)) (rest : Backwards it j xs) : Backwards it i (x :: xs)

/-- Every name that is not defined is reported, in the reverse of the order given. The link succeeds
exactly if there is none, or if errors do not stop the output. -/
theorem reports (it : core.iter.traits.double_ended.DoubleEndedIterator I Str)
    (test : core.ops.function.FnMut D Str Bool) (tell : core.ops.function.FnMut W Str Unit)
    (d : D) (w : W) (keep : Bool) (given : I) (names : List Str) (listed : Backwards it given names.reverse)
    (defined : Str → Bool) (tests : ∀ x ∈ names, test.call_mut d x = ok (defined x,d))
    (told : W → List Str) (tells : ∀ w x, ∃ w', tell.call_mut w x = ok ((),w') ∧ told w' = told w ++ [x]) :
    ∃ w', required.visit_missing it test tell given d keep w = ok (keep || names.all defined,w') ∧
      told w' = told w ++ names.reverse.filter fun x => !defined x := by
  unfold required.visit_missing required.visit_missing_loop
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default,core.iter.traits.iterator.Iterator.rev.default,bind_ok]
  suffices walk : ∀ (xs : List Str) (i : I) (w : W) (so_far : Bool), (∀ x ∈ xs, test.call_mut d x = ok (defined x,d)) →
      Backwards it i xs → ∃ w', loop (fun (iter,d,w,accepted) => required.visit_missing_loop.body it test tell keep iter d w accepted)
        (⟨i⟩,d,w,so_far) = ok (if xs.all defined then so_far else keep,w') ∧ told w' = told w ++ xs.filter fun x => !defined x by
    obtain ⟨w',run,log⟩ := walk names.reverse given w true (fun x hx => tests x (List.mem_reverse.mp hx)) listed
    refine ⟨w',run.trans ?_,log⟩
    rw [List.all_reverse]
    cases names.all defined <;> simp
  intro xs
  induction xs with
  | nil =>
    intro i w so_far _ back
    cases back with
    | nil stop =>
      refine ⟨w,LoopRounds.last ?_,by simp⟩
      simp [required.visit_missing_loop.body,core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,stop]
  | cons x xs ih =>
    intro i w so_far known back
    cases back with
    | cons step rest =>
      have is := known x (by simp)
      have later := fun y hy => known y (List.mem_cons_of_mem x hy)
      by_cases yes : defined x
      · obtain ⟨w',run,log⟩ := ih _ w so_far later rest
        refine ⟨w',(LoopRounds.more ?_).trans (run.trans (by simp [yes])),by simp [log,yes]⟩
        simp [required.visit_missing_loop.body,core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,step,is,yes]
      · obtain ⟨w1,tell1,log1⟩ := tells w x
        obtain ⟨w',run,log⟩ := ih _ w1 keep later rest
        refine ⟨w',(LoopRounds.more ?_).trans (run.trans (by simp [yes])),by simp [log,log1,yes]⟩
        simp [required.visit_missing_loop.body,core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,step,is,yes,tell1]

/-- A definition in the output satisfies a requirement. One in a library does if the library is kept, and an
undefined name does not. The provider is asked only about a library's definition. -/
theorem provided {P : Type} (ask : core.ops.function.FnOnce P Unit Bool) (p : P) (d : Option bald_resolve_types.Definition) :
    required.satisfied ask d p = match d with
      | some (.Dynamic _ _ _ _) => ask.call_once p ()
      | none | some .WeakUndef | some .DeferredUndef => ok false
      | _ => ok true := by
  unfold required.satisfied
  cases d with
  | none => rfl
  | some d => cases d <;> rfl

#print axioms reports
#print axioms provided
end RequiredNames
