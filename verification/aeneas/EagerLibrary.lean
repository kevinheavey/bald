import EagerRows
import AppendRows

/-! The events that Bald notes for a shared library, before the scan of the archives starts: its references, then its definitions. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_group_growing (EagerName)
open bald_resolve_extract_pipeline.bald_resolve_scan_order (Visit)
open bald_resolve_extract_pipeline.bald_dynamic (SharedObject DsoRef)
open core.iter.traits.iterator
namespace EagerLibrary
open GroupNotes (Eager Kind Named)
open EagerRows (Names)
open PartialLoop (bound)
variable {σ : Type} [Foreign σ] [Calls σ]
variable {R K : Type} {names : Names R} {keeps : core.ops.function.Fn K EagerName Bool} {rename : R} {keep : K}

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

deriving instance DecidableEq for bald_dynamic.DsoRefKind

/-- What a reference of a library does. -/
def kindOf (r : DsoRef) : Kind := if r.kind = .Strong then .StrongReference else .WeakReference

/-- The event of a reference. It has its new name, if it gets one. -/
def Asked (names : Names R) (rename : R) (v : Visit) (r : DsoRef) (e : Eager) : Prop := e.1 = v ∧ e.2.2 = kindOf r ∧ Named names rename r.name e.2.1.bytes
/-- The event of a definition. -/
def Defined (v : Visit) (n : Slice Std.U8) (e : Eager) : Prop := e.1 = v ∧ e.2.2 = .StrongDefinition ∧ e.2.1.bytes = n

theorem strong_exact (r : DsoRef) : bald_dynamic.DsoRefKind.Insts.CoreCmpPartialEqDsoRefKind.eq r.kind .Strong = ok (decide (r.kind = .Strong)) := by
  cases r.kind <;>
    simp [bald_dynamic.DsoRefKind.Insts.CoreCmpPartialEqDsoRefKind.eq, Discriminant.read_discriminant, bald_dynamic.DsoRefKind.read_discriminant]

abbrev Refs := core.slice.iter.Iter DsoRef

theorem refs_loop (all : ∀ n, keeps.call keep n = ok true) {v : Visit} {body : Refs × alloc.vec.Vec Eager → Result (ControlFlow (Refs × alloc.vec.Vec Eager) (alloc.vec.Vec Eager))}
    (steps : ∀ it E, body (it, E) = (do
      let (o, it') ← core.slice.iter.IteratorSliceIter.next it
      match o with
      | none => ok (done E)
      | some r => do
        let strong ← bald_dynamic.DsoRefKind.Insts.CoreCmpPartialEqDsoRefKind.eq r.kind .Strong
        let kind ← if strong then ok bald_resolve_group_growing.Event.StrongReference else ok bald_resolve_group_growing.Event.WeakReference
        let E' ← bald_resolve_group_growing.eager.add_event names keeps r.name kind none v (none, rename, keep) E
        ok (cont (it', E'))))
    {refs : Slice DsoRef} {E E' : alloc.vec.Vec Eager} (run : loop body (⟨refs, 0⟩, E) = ok E') :
    ∃ l, E'.val = E.val ++ l ∧ List.Forall₂ (Asked names rename v) refs.val l := by
  refine PartialLoop.returns (inv := fun x : Refs × alloc.vec.Vec Eager => ∃ s l, refs.val = s ++ LoopWalk.items x.1 ∧ x.2.val = E.val ++ l ∧ List.Forall₂ (Asked names rename v) s l)
    (post := fun E' => ∃ l, E'.val = E.val ++ l ∧ List.Forall₂ (Asked names rename v) refs.val l) ?_ ⟨[], [], by simp [LoopWalk.items], by simp, .nil⟩ run
  clear run
  rintro ⟨it, F⟩ r ⟨s, l, split_, sofar, each⟩ step
  dsimp only at split_ sofar
  rw [steps] at step
  rcases LoopWalk.next_item it with ⟨e, nx⟩ | ⟨x, it', e, nx⟩
  · have step := (Straight.pass nx _).symm.trans step
    cases ok_inj step
    rw [e, List.append_nil] at split_
    exact ⟨l, sofar, split_ ▸ each⟩
  · have step := (Straight.pass nx _).symm.trans step
    have step := (Straight.pass (strong_exact x) _).symm.trans step
    have kind : (if decide (x.kind = .Strong) = true then ok bald_resolve_group_growing.Event.StrongReference else ok bald_resolve_group_growing.Event.WeakReference : Result Kind) = ok (kindOf x) := by
      unfold kindOf; by_cases h : x.kind = .Strong <;> simp [h]
    have step := (Straight.pass kind _).symm.trans step
    obtain ⟨F', add, step⟩ := bound step
    cases ok_inj step
    obtain ⟨y, more, h1, h2, h3⟩ := EagerRows.add_exact all add
    have ref : EagerRows.refers (kindOf x) = true := by unfold kindOf; split <;> rfl
    rw [ref] at h3
    exact ⟨s ++ [x], l ++ [y], by rw [split_, e]; simp, by rw [more, sofar]; simp, List.rel_append each (.cons ⟨h1, h2, h3⟩ .nil)⟩

theorem keys_loop (all : ∀ n, keeps.call keep n = ok true) {v : Visit} {I : Type} {it : Iterator I (Slice Std.U8)} {confirm : Std.Usize → Result (Option Std.U64)}
    {body : core.iter.adapters.enumerate.Enumerate I × alloc.vec.Vec Eager → Result (ControlFlow (core.iter.adapters.enumerate.Enumerate I × alloc.vec.Vec Eager) (alloc.vec.Vec Eager))}
    (steps : ∀ i E, body (i, E) = (do
      let (o, i') ← core.iter.adapters.enumerate.IteratorEnumerate.next it i
      match o with
      | none => ok (done E)
      | some (at_, n) => do
        let c ← confirm at_
        let E' ← bald_resolve_group_growing.eager.add_event names keeps n .StrongDefinition c v (none, rename, keep) E
        ok (cont (i', E')))) {i : I} {ks : List (Slice Std.U8)} (gives : it.Yields i ks) :
    ∀ {c : Std.Usize} {E E' : alloc.vec.Vec Eager}, loop body (⟨i, c⟩, E) = ok E' → ∃ l, E'.val = E.val ++ l ∧ List.Forall₂ (Defined v) ks l := by
  induction gives with
  | nil stop =>
    intro c E E' run
    obtain ⟨r, one, rest⟩ := AppendRows.loop_ok run
    rw [steps] at one
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next at one
    obtain ⟨⟨o, i'⟩, one1, one⟩ := bound one
    have one1 := (Straight.pass stop _).symm.trans one1
    cases ok_inj one1
    cases ok_inj one
    have rest : E = E' := rest
    exact ⟨[], by rw [rest]; simp, .nil⟩
  | cons step _ ih =>
    intro c E E' run
    obtain ⟨r, one, rest⟩ := AppendRows.loop_ok run
    rw [steps] at one
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next at one
    obtain ⟨⟨o, i'⟩, one1, one⟩ := bound one
    have one1 := (Straight.pass step _).symm.trans one1
    obtain ⟨c', _, one1⟩ := bound one1
    cases ok_inj one1
    obtain ⟨_, _, one⟩ := bound one
    obtain ⟨F, add, one⟩ := bound one
    cases ok_inj one
    obtain ⟨y, more, h1, h2, h3⟩ := EagerRows.add_exact all add
    obtain ⟨l, h, each⟩ := ih rest
    exact ⟨y :: l, by rw [h, more]; simp, .cons ⟨h1, h2, h3⟩ each⟩

/-- `Definitions::keys` walks these names. -/
def Lists (d : bald_dso_definitions.Definitions (σ := σ)) (ks : List (Slice Std.U8)) : Prop :=
  ∃ it, bald_dso_definitions.Definitions.keys (σ := σ) d = ok it ∧ (IteratorChain
    (IteratorFlatten (IteratorIntoIterOption (core.slice.iter.Iter (Slice Std.U8))) (core.iter.traits.collect.IntoIterator.Blanket (IteratorSliceIter (Slice Std.U8))) (IteratorSliceIter (Slice Std.U8)))
    (IteratorFlatten (IteratorIntoIterOption (core.iter.adapters.map.Map (bald_dso_definitions.Iter (σ := σ)) bald_dso_definitions.Definitions.keys.closure_2.closure))
      (core.iter.traits.collect.IntoIterator.Blanket (IteratorMap (bald_dso_definitions.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedASharedLinkSliceU8SharedASharedLinkDsoSym (σ := σ))
        (bald_dso_definitions.Definitions.keys.closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairShared13Shared14SliceU8Shared15Shared16DsoSymShared18Shared19SliceU8 (σ := σ))))
      (IteratorMap (bald_dso_definitions.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedASharedLinkSliceU8SharedASharedLinkDsoSym (σ := σ))
        (bald_dso_definitions.Definitions.keys.closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairShared13Shared14SliceU8Shared15Shared16DsoSymShared18Shared19SliceU8 (σ := σ))))).Yields it ks

/-- The events of a library that the link has. -/
def Tells (names : Names R) (rename : R) (dso : SharedObject (σ := σ)) (ks : List (Slice Std.U8)) (v : Visit) (l : List Eager) : Prop :=
  ∃ l1 l2, l = l1 ++ l2 ∧ List.Forall₂ (Asked names rename v) dso.refs.val l1 ∧ List.Forall₂ (Defined v) ks l2

/-- **A library's events are those of its references and then its definitions**, or none if it came with `--as-needed` and nothing needs it. -/
theorem library_exact (all : ∀ n, keeps.call keep n = ok true) {par} {dso : SharedObject (σ := σ)} {ks} (lists : Lists dso.defs ks) {kept : Bool} {v : Visit} {E E' : alloc.vec.Vec Eager}
    (run : bald_resolve_group_growing.eager.library_events (σ := σ) names keeps par (dso, kept) v (none, rename, keep) E = ok E') :
    ∃ l, E'.val = E.val ++ l ∧ if dso.as_needed = true ∧ kept = false then l = [] else Tells names rename dso ks v l := by
  unfold bald_resolve_group_growing.eager.library_events at run
  obtain ⟨it, keys, gives⟩ := lists
  by_cases needed : dso.as_needed = true
  · have run := (ite_eq_left needed).symm.trans run
    cases kept with
    | false =>
      cases ok_inj run
      exact ⟨[], by simp, by simp [needed]⟩
    | true =>
      have run := (ite_eq_left rfl).symm.trans run
      have run := (Straight.pass (x := (⟨alloc.vec.Vec.deref dso.refs, 0⟩ : Refs)) rfl _).symm.trans run
      obtain ⟨F, first, run⟩ := bound run
      obtain ⟨told, _, run⟩ := bound run
      have run := (Straight.pass keys _).symm.trans run
      have run := (Straight.pass rfl _).symm.trans run
      obtain ⟨l1, h1, e1⟩ := refs_loop all (fun _ _ => rfl) first
      obtain ⟨l2, h2, e2⟩ := keys_loop all (confirm := fun at_ => core.option.Option.map (bald_resolve_group_growing.eager.library_events.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU64U64 names keeps) told at_) (fun i E => by
        show bald_resolve_group_growing.eager.library_events_loop1.body names keeps v none rename keep told i E = _
        unfold bald_resolve_group_growing.eager.library_events_loop1.body
        congr 1
        funext ⟨o, _⟩
        rcases o with _ | ⟨_, _⟩ <;> rfl) gives run
      exact ⟨l1 ++ l2, by rw [h2, h1, List.append_assoc], by rw [ite_eq_right (by simp)]; exact ⟨l1, l2, rfl, by simpa [alloc.vec.Vec.deref] using e1, e2⟩⟩
  · have run := (ite_eq_right needed).symm.trans run
    have run := (Straight.pass (x := (⟨alloc.vec.Vec.deref dso.refs, 0⟩ : Refs)) rfl _).symm.trans run
    obtain ⟨F, first, run⟩ := bound run
    obtain ⟨told, _, run⟩ := bound run
    have run := (Straight.pass keys _).symm.trans run
    have run := (Straight.pass rfl _).symm.trans run
    obtain ⟨l1, h1, e1⟩ := refs_loop all (fun _ _ => rfl) first
    obtain ⟨l2, h2, e2⟩ := keys_loop all (confirm := fun at_ => core.option.Option.map (bald_resolve_group_growing.eager.library_events.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU64U64 names keeps) told at_) (fun i E => by
      show bald_resolve_group_growing.eager.library_events_loop3.body names keeps v none rename keep told i E = _
      unfold bald_resolve_group_growing.eager.library_events_loop3.body
      congr 1
      funext ⟨o, _⟩
      rcases o with _ | ⟨_, _⟩ <;> rfl) gives run
    exact ⟨l1 ++ l2, by rw [h2, h1, List.append_assoc], by rw [ite_eq_right (by simp [needed])]; exact ⟨l1, l2, rfl, by simpa [alloc.vec.Vec.deref] using e1, e2⟩⟩
#print axioms library_exact
end EagerLibrary
