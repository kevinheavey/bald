import DsoLibrary

/-! The names that `Definitions::keys` walks, for a library as the parser returns it. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator core.iter.adapters.flatten
namespace bald_dynamic
namespace bald_dso_definitions

/-! # The iterator over what an option holds -/

section flattened
variable {A J : Type} {it : Iterator J A}

/-- `keys` flattens an option of an iterator for each half of its walk. -/
abbrev Held (it : Iterator J A) : Iterator (Flatten (core.option.IntoIter J) J A J) A :=
  IteratorFlatten (IteratorIntoIterOption J) (core.iter.traits.collect.IntoIterator.Blanket it) it

theorem inner_step {o : Option (core.option.IntoIter J)} {j j' : J} {x : A} (step : it.next j = ok (some x,j')) :
    (Held it).next ⟨o,some j⟩ = ok (some x,⟨o,some j'⟩) := by
  show Flatten.next _ _ _ _ = _
  unfold Flatten.next FlatMap.next
  rw [LoopRounds.last (y := (some x,⟨o,(),some j'⟩)) (by simp [step])]
  simp

theorem empty_step : (Held it).next ⟨some ⟨none⟩,none⟩ = ok (none,⟨none,none⟩) := by
  show Flatten.next _ _ _ _ = _
  unfold Flatten.next FlatMap.next
  rw [LoopRounds.last (y := (none,⟨none,(),none⟩)) (by simp [core.option.IntoIter.next])]
  simp

theorem stop_step {j j' : J} (stop : it.next j = ok (none,j')) : (Held it).next ⟨some ⟨none⟩,some j⟩ = ok (none,⟨none,none⟩) := by
  refine Eq.trans ?_ (empty_step (it := it))
  show Flatten.next _ _ _ _ = Flatten.next _ _ _ _
  unfold Flatten.next FlatMap.next
  rw [LoopRounds.more (y := ⟨some ⟨none⟩,(),none⟩) (by simp [stop])]

theorem start_step {j : J} : (Held it).next ⟨some ⟨some j⟩,none⟩ = (Held it).next ⟨some ⟨none⟩,some j⟩ := by
  show Flatten.next _ _ _ _ = Flatten.next _ _ _ _
  unfold Flatten.next FlatMap.next
  rw [LoopRounds.more (y := ⟨some ⟨none⟩,(),some j⟩) (by simp [core.option.IntoIter.next,Flatten.identity])]

theorem inner_yields {j : J} {xs : List A} (yields : it.Yields j xs) : (Held it).Yields ⟨some ⟨none⟩,some j⟩ xs := by
  induction yields with
  | nil stop => exact .nil (stop_step stop)
  | cons step _ ih => exact .cons (inner_step step) ih

/-- An option gives what its iterator gives, or nothing. -/
theorem held_yields {o : Option J} {xs : List A} (yields : ∀ j, o = some j → it.Yields j xs) (empty : o = none → xs = []) :
    (Held it).Yields ⟨some ⟨o⟩,none⟩ xs := by
  cases o with
  | none => rw [empty rfl]; exact .nil empty_step
  | some j =>
    cases inner_yields (yields j rfl) with
    | nil stop => exact .nil (start_step.trans stop)
    | cons step rest => exact .cons (start_step.trans step) rest
end flattened

/-! # The keys -/

variable {σ : Type} [Foreign σ] [Calls σ]

open Definitions.keys in
variable (σ) in
/-- The iterator that `keys` returns: the list of the parser, then the map. One of the two is empty. -/
abbrev walk := IteratorChain (Held (IteratorSliceIter (Slice Std.U8)))
  (Held (IteratorMap (Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedASharedLinkSliceU8SharedASharedLinkDsoSym (σ := σ))
    closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairShared13Shared14SliceU8Shared15Shared16DsoSymShared18Shared19SliceU8))

open Definitions.keys in
/-- **The keys of a library are those that the parser stored, in their order.** The library has to be exact, that is, no name has two definitions, and
nobody may have edited it since. Otherwise `keys` walks the map, whose order is another. -/
theorem keys_ok {content} (cells : Cells σ content) {d : Definitions (σ := σ)} {s : Source (σ := σ)} (source : d.source = some s) (unedited : d.edited = false)
    (exact_ : Source.impl.exact s = ok true) : ∃ it, d.keys = ok it ∧
      (walk σ).Yields it s.list.keys.val := by
  have reach : d.exact = ok (some s) := by
    unfold Definitions.exact
    simp only [source,core.option.Option.as_deref,cells.shared,Std.bind_ok,core.option.Option.filter,
      Definitions.exact.closure.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1SourceBool.call_once,exact_,ite_true]
  refine ⟨⟨some ⟨some ⟨some ⟨alloc.vec.Vec.deref s.list.keys,0⟩⟩,none⟩,⟨some ⟨none⟩,none⟩⟩,?_,?_⟩
  · unfold Definitions.keys
    simp only [reach,core.option.Option.filter,closure.Insts.CoreOpsFunctionFnOnceTupleShared5Shared1SourceBool.call_once,unedited,Std.bind_ok,
      Bool.false_eq_true,not_false_eq_true,decide_true,ite_true,core.option.Option.map,core.option.Option.is_none,core.bool.Bool.then,
      closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1SourceIter3Shared4SliceU8.call_once,core.slice.Slice.iter]
    simp [core.option.IntoIter.into_iter,core.iter.traits.iterator.Iterator.flatten.default,core.iter.traits.iterator.Iterator.chain.default]
  · have first := held_yields (it := IteratorSliceIter (Slice Std.U8)) (o := some ⟨alloc.vec.Vec.deref s.list.keys,0⟩) (xs := s.list.keys.val)
      (fun j is => by cases is; have := Iterator.Yields.ofSlice (alloc.vec.Vec.deref s.list.keys) 0; rwa [List.drop_zero,deref_val] at this) (fun h => by cases h)
    have second := held_yields (it := IteratorMap Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedASharedLinkSliceU8SharedASharedLinkDsoSym
          closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairShared13Shared14SliceU8Shared15Shared16DsoSymShared18Shared19SliceU8) (o := none) (xs := [])
      (fun j is => by cases is) (fun _ => rfl)
    have := first.chain second
    rwa [List.append_nil] at this

#print axioms keys_ok
end bald_dso_definitions

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The same for what the parser returns. `Read.rows` says what these names are. -/
theorem Read.keys {content} {l : Library (σ := σ)} {h t d s} (read : Read content l h t d s) (cells : bald_dso_definitions.Cells σ content)
    (exact_ : bald_dso_definitions.Source.impl.exact s = ok true) :
    ∃ it, d.keys = ok it ∧ (bald_dso_definitions.walk σ).Yields it s.list.keys.val := bald_dso_definitions.keys_ok cells read.source read.unedited exact_

#print axioms Read.keys
end bald_dynamic
