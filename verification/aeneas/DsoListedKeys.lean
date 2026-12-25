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

/-! # The keys of a library in which a name has two definitions

`keys` walks the map then. -/

/-- **What the proofs assume of a `HashMap`**: a walk meets each entry once, in some order. -/
def EachEntry (σ : Type) [Foreign σ] [Calls σ] : Prop := ∀ m : Map, ∃ it l, std.collections.hash.map.HashMap.iter (σ := σ) m = ok it ∧
  IteratorStream.Reads (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next (σ := σ)) it l ∧ l.Perm m.entries

/-- The names of a library's walk over its map are those of the map. -/
private theorem map_yields {it} {l : List (Slice Std.U8 × DsoSym)}
    (reads : IteratorStream.Reads (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next (σ := σ)) it l) :
    (Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedASharedLinkSliceU8SharedASharedLinkDsoSym (σ := σ)).Yields (.Map it) l := by
  induction reads with
  | nil stop => exact .nil ((Straight.pass stop _).trans rfl)
  | cons step _ ih => exact .cons ((Straight.pass step _).trans rfl) ih

/-- A name has a value in the map if it is one of the keys, and only then. -/
private theorem bound_some (plain : Nat) (record : Nat → DsoSym) (key : Slice Std.U8) (rows : List (Slice Std.U8 × Std.U32)) :
    ∀ at_ c, (bound plain record key at_ rows c).isSome ↔ c.isSome ∨ key ∈ rows.map (·.1) := by
  induction rows with
  | nil => intro at_ c; simp [bound]
  | cons r rows ih =>
    intro at_ c
    obtain ⟨k,i⟩ := r
    rw [bound,ih]
    by_cases h : key = k <;> simp [h]

private theorem look_some (m : Map) (key : Slice Std.U8) : (look m key).isSome ↔ key ∈ m.entries.map (·.1) := by
  classical
  unfold look
  rw [Option.isSome_map,List.find?_isSome,List.mem_map]
  constructor
  · rintro ⟨e,mem,is⟩; exact ⟨e,mem,(by simpa using is : key = e.1).symm⟩
  · rintro ⟨e,mem,rfl⟩; exact ⟨e,mem,by simp⟩

open Definitions.keys in
/-- **A library in which a name has two definitions still shows the names that the parser listed**, each once and in some order. -/
theorem map_keys {content} (cells : Cells σ content) (entries : EachEntry σ) {d : Definitions (σ := σ)} {s : Source (σ := σ)} (parsed : Parsed content d s)
    (twice : Source.impl.exact s = ok false) : ∃ it ks, d.keys = ok it ∧ (walk σ).Yields it ks ∧ ∀ q, q ∈ ks ↔ q ∈ s.list.keys.val := by
  classical
  have count : s.lookup.syms.val.length ≤ Std.Usize.max := by scalar_tac
  have each (i : Nat) : ∃ r, i < s.lookup.syms.val.length → ∀ u : Std.Usize, u.val = i → s.record u = ok r := by
    by_cases h : i < s.lookup.syms.val.length
    · obtain ⟨r,run,_⟩ := filled_ok cells s parsed.made (Usize.ofNatCore i (by scalar_tac)) h
      exact ⟨r,fun _ u is => by rw [← run]; congr 1; exact UScalar.eq_of_val_eq is⟩
    · exact ⟨⟨0#u8,false,false,false,0#u8,false,0#u16,0#u64,0#u64,none⟩,fun x => absurd x h⟩
  choose record are using each
  have length : (Slice.len s.lookup.syms).val = s.lookup.syms.val.length := by simp
  obtain ⟨m,run,looks⟩ := bind_all_ok Source.build_map.closure.Insts.CoreOpsFunctionFnTupleUsizeShared1DsoSym s record s.list
    (Slice.len s.lookup.syms) parsed.listed.paired (by rw [length]; exact parsed.small) (fun i mem => are i.val (parsed.listed.inside i mem) _ (by simp)) cells
  have build : s.build_map = ok m := (Straight.pass (show bald_dso_gnu_hash.Lookup.symbols s.lookup = ok s.lookup.syms from rfl) _).trans run
  have mapped := map_of cells parsed.source (fun m' h => ParseRun.same ((parsed.cell m' h).symm.trans build)) build
  have names (q : Slice Std.U8) : q ∈ m.entries.map (·.1) ↔ q ∈ s.list.keys.val := by
    have : s.list.rows.map (·.1) = s.list.keys.val := List.map_fst_zip (Nat.le_of_eq parsed.listed.paired.symm)
    rw [← look_some,looks,bound_some,this]; simp
  obtain ⟨it,l,start,yields,perm⟩ := entries m
  have reach : d.exact = ok none := by
    unfold Definitions.exact
    simp only [parsed.source,core.option.Option.as_deref,cells.shared,Std.bind_ok,core.option.Option.filter,
      Definitions.exact.closure.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1SourceBool.call_once,twice]
    simp
  have walked : d.walk none = ok (.Map it) := by
    unfold Definitions.walk
    exact (Straight.pass reach _).trans ((Straight.pass mapped _).trans ((Straight.pass start _).trans rfl))
  refine ⟨⟨some ⟨some ⟨none⟩,none⟩,⟨some ⟨some ⟨.Map it,()⟩⟩,none⟩⟩,l.map (·.1),?_,?_,fun q => ?_⟩
  · unfold Definitions.keys
    simp only [reach,core.option.Option.filter,Std.bind_ok,core.option.Option.map,core.option.Option.is_none,core.bool.Bool.then,
      closure_2.Insts.CoreOpsFunctionFnOnceTupleMapIterclosure.call_once,walked]
    simp [core.option.IntoIter.into_iter,core.iter.traits.iterator.Iterator.flatten.default,core.iter.traits.iterator.Iterator.chain.default,
      core.iter.traits.iterator.Iterator.map.default]
  · have first := held_yields (it := IteratorSliceIter (Slice Std.U8)) (o := none) (xs := []) (fun j is => by cases is) (fun _ => rfl)
    have second := held_yields (it := IteratorMap Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedASharedLinkSliceU8SharedASharedLinkDsoSym
          closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairShared13Shared14SliceU8Shared15Shared16DsoSymShared18Shared19SliceU8) (o := some ⟨.Map it,()⟩) (xs := l.map (·.1))
      (fun j is => by cases is; exact (map_yields yields).map closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairShared13Shared14SliceU8Shared15Shared16DsoSymShared18Shared19SliceU8 () (·.1) fun _ _ => rfl) (fun h => by cases h)
    have := first.chain second
    rwa [List.nil_append] at this
  · rw [← names q]; exact (perm.map (·.1)).mem_iff

#print axioms keys_ok
#print axioms map_keys
end bald_dso_definitions

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The same for what the parser returns. `Read.rows` says what these names are. -/
theorem Read.keys {content} {l : Library (σ := σ)} {h t d s} (read : Read content l h t d s) (cells : bald_dso_definitions.Cells σ content)
    (exact_ : bald_dso_definitions.Source.impl.exact s = ok true) :
    ∃ it, d.keys = ok it ∧ (bald_dso_definitions.walk σ).Yields it s.list.keys.val := bald_dso_definitions.keys_ok cells read.source read.unedited exact_

#print axioms Read.keys
end bald_dynamic
