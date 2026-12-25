import IndexedSearch

/-! How many libraries a search may skip after `--as-needed`: none of them defines the name, and if no library does, none of them says what type it expects. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator
namespace bald_dso_first_definition
set_option maxHeartbeats 1000000
section
variable {σ : Type} [Foreign σ] [Calls σ]
/-- The iterator that `typed_names` returns. -/
abbrev Typed (σ : Type) [Foreign σ] [Calls σ] := IteratorMap (IteratorFilter (IteratorSliceIter (bald_dynamic.DsoRef (σ := σ)))
    bald_dynamic.SharedObject.typed_names.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2DsoRefBool) bald_dynamic.SharedObject.typed_names.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1DsoRefShared3SliceU8

/-- `refs` says of which names the references of each library say the type. -/
def Refers (refs : Library σ → List (Slice Std.U8)) (u : Library σ) : Prop :=
  ∃ it, bald_dynamic.SharedObject.typed_names u = ok it ∧ (Typed σ).Yields it (refs u)

open Classical in
theorem add_typed_ok {refs : Library σ → List (Slice Std.U8)} {u : Library σ} (refers : Refers refs u) (m : Leading Std.Usize) (i : Std.Usize) :
    ∃ m', mention.add_typed m u i = ok m' ∧ ∀ q, look m' q = (look m q).or (if q ∈ refs u then some i else none) := by
  obtain ⟨it,start,yields⟩ := refers
  suffices all : ∀ m, ∃ m', mention.add_typed_loop it m i = ok m' ∧ ∀ q, look m' q = (look m q).or (if q ∈ refs u then some i else none) by
    obtain ⟨m',run,is⟩ := all m
    exact ⟨m',by unfold mention.add_typed; exact (Straight.pass start _).trans run,is⟩
  clear start
  generalize refs u = ks at yields
  induction yields with
  | nil stop =>
    intro m
    refine ⟨m,?_,fun q => by simp⟩
    unfold mention.add_typed_loop
    refine LoopRounds.last ?_
    unfold mention.add_typed_loop.body
    exact (Straight.pass stop _).trans rfl
  | @cons s t x xs step _ ih =>
    intro m
    obtain ⟨m1,one,is1⟩ := add_key_ok m x i
    obtain ⟨m2,rest,is2⟩ := ih m1
    refine ⟨m2,?_,fun q => ?_⟩
    · unfold mention.add_typed_loop at rest ⊢
      refine (LoopRounds.more ?_).trans rest
      unfold mention.add_typed_loop.body
      exact (Straight.pass step _).trans ((Straight.pass one _).trans rfl)
    · rw [is2,is1,Option.or_assoc]
      congr 1
      by_cases h : q = x <;> by_cases k : q ∈ xs <;> simp [h,k]

open mention.FirstMentions.skip.closure.Insts.CoreOpsFunctionFnOnceTupleHashMapShared2SliceU8UsizeFxBuildHasherGlobal in
open Classical in
/-- The map that `skip` makes leads each name to the first library that refers to it with a type. -/
theorem typed_ok {refs : Library σ → List (Slice Std.U8)} {i : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.copied.Copied (core.slice.iter.Iter (Library σ)))} {ys : List (Std.Usize × Library σ)}
    (reads : IteratorStream.Reads (IteratorEnumerate (IteratorCopied (IteratorSliceIter (Library σ)) (Shared0T.Insts.CoreMarkerCopy (Library σ)))).next i ys) :
    (∀ y ∈ ys, Refers refs y.2) → ∀ m, ∃ m', call_once_loop i m = ok m' ∧
      ∀ q, look m' q = (look m q).or (ys.findSome? fun y => if q ∈ refs y.2 then some y.1 else none) := by
  induction reads with
  | @nil i j stop =>
    intro _ m
    refine ⟨m,?_,fun q => by simp⟩
    unfold call_once_loop
    refine LoopRounds.last ?_
    unfold call_once_loop.body
    exact (Straight.pass stop _).trans rfl
  | @cons i j x xs step _ ih =>
    intro refers m
    obtain ⟨m1,one,is1⟩ := add_typed_ok (refers x (by simp)) m x.1
    obtain ⟨m2,rest,is2⟩ := ih (fun y mem => refers y (List.mem_cons_of_mem _ mem)) m1
    refine ⟨m2,?_,fun q => ?_⟩
    · unfold call_once_loop at rest ⊢
      refine (LoopRounds.more ?_).trans rest
      unfold call_once_loop.body
      exact (Straight.pass step _).trans ((Straight.pass one _).trans rfl)
    · rw [is2,is1,Option.or_assoc,List.findSome?_cons]
      by_cases h : q ∈ refs x.2 <;> simp [h]

/-- Neither of these libraries comes before the one that describes the import. -/
def Skips (v : List (Library σ)) (found : Library σ → Option (bald_dso_definitions.DsoSym (σ := σ))) (refs : Library σ → List (Slice Std.U8)) (text : Slice Std.U8) (k : Nat) : Prop :=
  k ≤ v.length ∧ (∀ u ∈ v.take k, found u = none) ∧ ((∀ u ∈ v, found u = none) → ∀ u ∈ v.take k, text ∉ refs u)

omit [Calls σ] in
private theorem numbered_take {v : List (Library σ)} {ys : List (Std.Usize × Library σ)} (numbered : Numbered 0 v ys) {before after : List (Std.Usize × Library σ)}
    {x : Std.Usize × Library σ} (is : ys = before ++ x :: after) : x.1.val ≤ v.length ∧ ∀ u ∈ v.take x.1.val, ∃ y ∈ before, y.2 = u := by
  have at_ := (numbered.2 before.length x (by simp [is])).1
  have size : ys.length = before.length + (after.length + 1) := by simp [is]
  have := numbered.1
  refine ⟨by omega,fun u mem => ?_⟩
  obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_take] at here
  split at here
  · rename_i less
    have low : j < before.length := by omega
    have own := (numbered.2 j before[j] (by rw [is,List.getElem?_append_left low,List.getElem?_eq_getElem low])).2
    exact ⟨before[j],List.getElem_mem low,Option.some.inj (own.symm.trans here)⟩
  · cases here

/-- **No library that Bald skips defines the name, and if none of them all does, no skipped one refers to it with a type.** -/
theorem skip_ok (empty : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (σ := σ) (Slice Std.U8) Std.Usize
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok ⟨[]⟩)
    {refs : Library σ → List (Slice Std.U8)} {m : mention.FirstMentions (σ := σ)} (fresh : ∀ cell, m.typed = some cell → cell.value = none)
    (refers : ∀ u ∈ m.definitions.dsos.val, Refers refs u) {text : Slice Std.U8} {found : Library σ → Option (bald_dso_definitions.DsoSym (σ := σ))}
    (gets : ∀ ys, Numbered 0 m.definitions.dsos.val ys → FirstDefinitions.get m.definitions text = ok (ys.findSome? fun x => (found x.2).map (x.1,·))) :
    ∃ k, mention.FirstMentions.skip m text = ok k ∧ Skips m.definitions.dsos.val found refs text k.val := by
  classical
  have zero : Skips m.definitions.dsos.val found refs text (0#usize : Std.Usize).val := ⟨Nat.zero_le _,by simp,by simp⟩
  have whole : IteratorStream.Reads (IteratorSliceIter _).next ⟨alloc.vec.Vec.deref m.definitions.dsos,0⟩ m.definitions.dsos.val := by
    have := IteratorStream.slice (alloc.vec.Vec.deref m.definitions.dsos)
    rwa [show (alloc.vec.Vec.deref m.definitions.dsos).val = m.definitions.dsos.val by simp [alloc.vec.Vec.deref]] at this
  obtain ⟨ys,numbered,reads⟩ := enumerate_reads _ (copied_reads _ (Shared0T.Insts.CoreMarkerCopy _) whole) 0#usize (by simp)
  have got := gets ys numbered
  have there (j : Nat) (u) (at_ : m.definitions.dsos.val[j]? = some u) : ∃ y ∈ ys, y.2 = u := by
    obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp at_
    have in_ : j < ys.length := by rw [numbered.1]; exact inside
    exact ⟨ys[j],List.getElem_mem in_,Option.some.inj ((numbered.2 j ys[j] (List.getElem?_eq_getElem in_)).2.symm.trans at_)⟩
  -- The rest of `skip` after the question whether to look at all.
  have look_ : ∃ k, (do
      let o ← FirstDefinitions.get m.definitions text
      match o with
      | none => match m.typed with
        | none => ok 0#usize
        | some typed => do
          let first ← bald_par.Once.get_or_init
            mention.FirstMentions.skip.closure.Insts.CoreOpsFunctionFnOnceTupleHashMapShared2SliceU8UsizeFxBuildHasherGlobal typed m
          let o1 ← std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) first text
          let o2 ← core.option.Option.copied core.marker.CopyUsize o1
          let i ← FirstDefinitions.library_count m.definitions
          ok (core.option.Option.unwrap_or o2 i)
      | some p => let (at_,_) := p; ok at_) = ok k ∧ Skips m.definitions.dsos.val found refs text k.val := by
    cases search : ys.findSome? fun x => (found x.2).map (x.1,·) with
    | some r =>
      rw [search] at got
      refine ⟨r.1,(Straight.pass got _).trans rfl,?_⟩
      obtain ⟨before,x,after,is,own,early⟩ := List.findSome?_eq_some_iff.mp search
      obtain ⟨d,here_,rfl⟩ := Option.map_eq_some_iff.mp own
      obtain ⟨most,front⟩ := numbered_take numbered is
      have mem : x.2 ∈ m.definitions.dsos.val := List.mem_of_getElem? (numbered.2 before.length x (by simp [is])).2
      refine ⟨most,fun u mem_ => ?_,fun none_ => ?_⟩
      · obtain ⟨y,at_,rfl⟩ := front u mem_
        simpa using early y at_
      · rw [none_ _ mem] at here_; cases here_
    | none =>
      rw [search] at got
      have none_ : ∀ u ∈ m.definitions.dsos.val, found u = none := by
        intro u mem
        obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
        obtain ⟨y,at_y,rfl⟩ := there j u at_
        simpa using List.findSome?_eq_none_iff.mp search y at_y
      cases cell : m.typed with
      | none => exact ⟨0#usize,(Straight.pass got _).trans rfl,zero⟩
      | some c =>
        obtain ⟨first,made,leads⟩ := typed_ok (refs := refs) reads (fun y mem => by
          obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
          exact refers _ (List.mem_of_getElem? (numbered.2 j y at_).2)) ⟨[]⟩
        have fills : bald_par.Once.get_or_init mention.FirstMentions.skip.closure.Insts.CoreOpsFunctionFnOnceTupleHashMapShared2SliceU8UsizeFxBuildHasherGlobal c m = ok first := by
          unfold bald_par.Once.get_or_init
          rw [fresh c cell]
          let libs : core.iter.adapters.copied.Copied (core.slice.iter.Iter (Library σ)) := ⟨⟨alloc.vec.Vec.deref m.definitions.dsos,0⟩⟩
          have one : FirstDefinitions.libraries m.definitions = ok libs := by
            unfold FirstDefinitions.libraries
            exact (Straight.pass (x := (⟨alloc.vec.Vec.deref m.definitions.dsos,0⟩ : core.slice.iter.Iter (Library σ))) rfl _).trans rfl
          have two : Iterator.enumerate.trait_default (IteratorCopied (IteratorSliceIter (Library σ)) (Shared0T.Insts.CoreMarkerCopy (Library σ))) libs = ok ⟨libs,0#usize⟩ := rfl
          exact (Straight.pass empty _).trans ((Straight.pass one _).trans ((Straight.pass two _).trans made))
        have gets_ : std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) first text = ok (look first text) := by
          rw [std.collections.hash.map.HashMap.get.spec _ _ first text id (fun _ _ => rfl) (same_text text)]; rfl
        have value := leads text
        rw [show look (⟨[]⟩ : Leading Std.Usize) text = none from rfl,Option.none_or] at value
        refine ⟨(look first text).getD (alloc.vec.Vec.len m.definitions.dsos),(Straight.pass got _).trans ?_,?_⟩
        · dsimp only
          refine (Straight.pass fills _).trans ((Straight.pass gets_ _).trans ?_)
          have count : FirstDefinitions.library_count m.definitions = ok (alloc.vec.Vec.len m.definitions.dsos) := rfl
          cases look first text with
          | some k => exact (Straight.pass (x := some k) rfl _).trans ((Straight.pass count _).trans rfl)
          | none => exact (Straight.pass (x := none) rfl _).trans ((Straight.pass count _).trans rfl)
        · cases which : look first text with
          | some k =>
            rw [which] at value
            obtain ⟨before,x,after,is,own,early⟩ := List.findSome?_eq_some_iff.mp value.symm
            obtain ⟨most,front⟩ := numbered_take numbered is
            have same : x.1 = k := by
              by_cases h : text ∈ refs x.2 <;> simp [h] at own; exact own
            subst same
            refine ⟨most,fun u mem => none_ u (List.mem_of_mem_take mem),fun _ u mem => ?_⟩
            obtain ⟨y,at_,rfl⟩ := front u mem
            simpa using early y at_
          | none =>
            rw [which] at value
            refine ⟨by simp,fun u mem => none_ u (List.mem_of_mem_take mem),fun _ u mem => ?_⟩
            obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take mem)
            obtain ⟨y,at_y,rfl⟩ := there j u at_
            simpa using List.findSome?_eq_none_iff.mp value.symm y at_y
  obtain ⟨k,ran,skips⟩ := look_
  unfold mention.FirstMentions.skip
  cases b : core.option.Option.is_some m.definitions.index with
  | true =>
    refine ⟨k,(Straight.pass (x := true) (by unfold FirstDefinitions.is_indexed; rw [b]) _).trans ?_,skips⟩
    exact ran
  | false =>
    cases cell : m.typed with
    | none => exact ⟨0#usize,(Straight.pass (x := false) (by unfold FirstDefinitions.is_indexed; rw [b]) _).trans (by simp [core.option.Option.is_none]),zero⟩
    | some c =>
      refine ⟨k,(Straight.pass (x := false) (by unfold FirstDefinitions.is_indexed; rw [b]) _).trans ?_,skips⟩
      rw [cell] at ran
      exact ran

private theorem step_of {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) : ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

/-- What `skip` asks: the search for definitions, and a cell that is still empty. -/
theorem mentions_new {par} {v : alloc.vec.Vec (Library σ)} {n : Std.Usize} {references : Bool} {m} (made : mention.FirstMentions.new par v n references = ok m) :
    FirstDefinitions.new par v n = ok m.definitions ∧ ∀ cell, m.typed = some cell → cell.value = none := by
  unfold mention.FirstMentions.new at made
  obtain ⟨_,_,made⟩ := step_of made
  obtain ⟨_,_,made⟩ := step_of made
  obtain ⟨_,_,made⟩ := step_of made
  obtain ⟨typed,cell,made⟩ := step_of made
  obtain ⟨d,search,made⟩ := step_of made
  cases ParseRun.same made
  refine ⟨search,fun c is => ?_⟩
  dsimp only at is
  subst is
  split at cell
  · obtain ⟨o,new_,cell⟩ := step_of cell
    cases ParseRun.same (show ok ⟨none⟩ = ok o from new_)
    cases ParseRun.same cell
    rfl
  · cases ParseRun.same cell

#print axioms add_typed_ok
#print axioms typed_ok
#print axioms skip_ok
#print axioms mentions_new
end

/-! # With the functions of `bald-dynamic` -/

variable {σ : Type} [_root_.bald_dynamic.Foreign σ] [_root_.bald_dynamic.Calls σ]

open Classical in
/-- Whether a reference says what type it expects. -/
noncomputable def saysType (r : _root_.bald_dynamic.DsoRef) : Bool := decide (r.kind ≠ .Needed ∧ r.sym_type ≠ _root_.bald_dynamic.bald_elf_types.STT_NOTYPE)

/-- The names of those references. -/
noncomputable def typedNames (u : _root_.bald_dynamic.SharedObject (σ := σ)) : List (Slice Std.U8) := (u.refs.val.filter saysType).map (·.«name»)

open Classical in
private theorem typed_exact (r : _root_.bald_dynamic.DsoRef) :
    _root_.bald_dynamic.SharedObject.typed_names.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2DsoRefBool.call_mut () r = ok (saysType r,()) := by
  have kind : core.cmp.PartialEq.ne.trait_default _root_.bald_dynamic.DsoRefKind.Insts.CoreCmpPartialEqDsoRefKind r.kind .Needed = ok (decide (r.kind ≠ .Needed)) := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    have : _root_.bald_dynamic.DsoRefKind.Insts.CoreCmpPartialEqDsoRefKind.eq r.kind .Needed = ok (decide (r.kind = .Needed)) := by
      cases r.kind <;> simp [_root_.bald_dynamic.DsoRefKind.Insts.CoreCmpPartialEqDsoRefKind.eq,Discriminant.read_discriminant,_root_.bald_dynamic.DsoRefKind.read_discriminant]
    refine (Straight.pass this _).trans ?_
    simp
  unfold _root_.bald_dynamic.SharedObject.typed_names.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2DsoRefBool.call_mut saysType
  refine (Straight.pass (x := decide (r.kind ≠ .Needed ∧ r.sym_type ≠ _root_.bald_dynamic.bald_elf_types.STT_NOTYPE)) ?_ _).trans rfl
  refine (Straight.pass kind _).trans ?_
  by_cases h : r.kind = .Needed
  · simp [h]
  · by_cases k : r.sym_type = _root_.bald_dynamic.bald_elf_types.STT_NOTYPE <;> simp [h,k]

theorem typed_refers (u : _root_.bald_dynamic.SharedObject (σ := σ)) : Refers (σ := Real σ) typedNames u := by
  have all := core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref u.refs) 0
  rw [List.drop_zero,show (alloc.vec.Vec.deref u.refs).val = u.refs.val by simp [alloc.vec.Vec.deref]] at all
  have some_ := all.filter _root_.bald_dynamic.SharedObject.typed_names.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2DsoRefBool () saysType (fun r _ => typed_exact r)
  have run : _root_.bald_dynamic.SharedObject.typed_names u = ok ⟨⟨⟨alloc.vec.Vec.deref u.refs,0⟩,()⟩,()⟩ := by
    unfold _root_.bald_dynamic.SharedObject.typed_names
    exact (Straight.pass (x := (⟨alloc.vec.Vec.deref u.refs,0⟩ : core.slice.iter.Iter _root_.bald_dynamic.DsoRef)) rfl _).trans
      ((Straight.pass (x := (⟨⟨alloc.vec.Vec.deref u.refs,0⟩,()⟩ : core.iter.adapters.filter.Filter (core.slice.iter.Iter _root_.bald_dynamic.DsoRef) Unit)) rfl _).trans rfl)
  exact ⟨_,run,some_.map _root_.bald_dynamic.SharedObject.typed_names.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1DsoRefShared3SliceU8 () (·.«name») (fun r _ => rfl)⟩

/-- **The libraries that Bald skips when it settles an import.** None of them defines the name. If no library of the list does, none of the skipped ones
says what type it expects. -/
theorem skipped {content} (cells : _root_.bald_dynamic.bald_dso_definitions.Cells σ content) {par} {v : alloc.vec.Vec (_root_.bald_dynamic.SharedObject (σ := σ))}
    {n : Std.Usize} {references : Bool} {m : mention.FirstMentions (σ := Real σ)} (made : mention.FirstMentions.new (σ := Real σ) par v n references = ok m)
    (few : v.val.length < 2^32) (large : 2^21 ≤ n.val * v.val.length → ∀ u ∈ v.val, Indexable content u)
    {text : Slice Std.U8} (clean : 0#u8 ∉ text.val) (hashes : ∃ h, _root_.bald_dynamic.bald_elf_hash.gnu_hash (σ := σ) text = ok h)
    {found : _root_.bald_dynamic.SharedObject (σ := σ) → Option _root_.bald_dynamic.bald_dso_definitions.DsoSym}
    (defines : ∀ u ∈ v.val, _root_.bald_dynamic.SharedObject.definition u text = ok (found u)) :
    ∃ k, mention.FirstMentions.skip m text = ok k ∧ Skips (σ := Real σ) v.val found typedNames text k.val := by
  obtain ⟨search,fresh⟩ := mentions_new made
  obtain ⟨same,gets⟩ := index_same cells search few large clean hashes
  subst same
  obtain ⟨h,hash⟩ := hashes
  refine skip_ok (σ := Real σ) rfl fresh (fun u _ => typed_refers u) (fun ys numbered => gets.trans ?_)
  obtain ⟨I,inst,it,zs,ask,numbered',reads⟩ := asks (σ := Real σ) ⟨m.definitions.dsos,none⟩ text rfl
  have same : zs = ys := by
    refine List.ext_getElem? fun i => ?_
    cases a : zs[i]? with
    | none => exact (List.getElem?_eq_none (by rw [numbered.1,← numbered'.1]; exact List.getElem?_eq_none_iff.mp a)).symm
    | some x =>
      have low : i < ys.length := by rw [numbered.1,← numbered'.1]; exact (List.getElem?_eq_some_iff.mp a).1
      obtain ⟨p1,q1⟩ := numbered'.2 i x a
      obtain ⟨p2,q2⟩ := numbered.2 i ys[i] (List.getElem?_eq_getElem low)
      rw [List.getElem?_eq_getElem low]
      exact congrArg some (Prod.ext (UScalar.eq_of_val_eq (p1.trans p2.symm)) (Option.some.inj (q1.symm.trans q2)))
  subst same
  refine ask.trans (_root_.bald_dynamic.first_exact (core.iter.traits.collect.IntoIterator.Blanket inst) it text rfl reads hash fun x at_ => ?_)
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp at_
  exact defines _ (List.mem_of_getElem? (numbered'.2 i x at_).2)

#print axioms typed_refers
#print axioms skipped
end bald_dso_first_definition
