import RetainedLibrary
import FindMap
import ParseRun

/-! The search for the library of an import may leave some libraries out: the result is the same if none of them has the name, and if they say
nothing about its type where no library has it. `skipped` in [MentionedLibraries](MentionedLibraries.lean) says this of the libraries that Bald leaves out. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator
namespace bald_dso_selection_policy
open bald_resolve_types (Global)
open bald_input_types (DsoId)
open bald_dynamic (SharedObject DsoRef)
open bald_dso_definitions (DsoSym)
set_option maxHeartbeats 1000000
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem step_of {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) : ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

open Classical in
/-- The type that a reference expects of this name, if it says one. -/
noncomputable def expects (text : Slice Std.U8) (r : DsoRef) : Option Std.U8 :=
  if r.kind ≠ .Needed ∧ r.«name» = text ∧ r.sym_type ≠ bald_elf_types.STT_NOTYPE then some r.sym_type else none

/-- The first such type of a library. -/
noncomputable def typeOf (text : Slice Std.U8) (u : SharedObject (σ := σ)) : Option Std.U8 := u.refs.val.findSome? (expects text)

private theorem expects_ok (g : Global (σ := σ)) (text) (named : bald_resolve_types.Global.impl.name g = ok text) (r : DsoRef) :
    selected_metadata.closure_4.closure.Insts.CoreOpsFunctionFnMutTupleShared10DsoRefOptionU8.call_mut g r = ok (expects text r,g) := by
  classical
  have kind : core.cmp.PartialEq.ne.trait_default bald_dynamic.DsoRefKind.Insts.CoreCmpPartialEqDsoRefKind r.kind bald_dynamic.DsoRefKind.Needed =
      ok (decide (r.kind ≠ .Needed)) := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    have : bald_dynamic.DsoRefKind.Insts.CoreCmpPartialEqDsoRefKind.eq r.kind .Needed = ok (decide (r.kind = .Needed)) := by
      cases r.kind <;> simp [bald_dynamic.DsoRefKind.Insts.CoreCmpPartialEqDsoRefKind.eq,Discriminant.read_discriminant,bald_dynamic.DsoRefKind.read_discriminant]
    refine (Straight.pass this _).trans ?_
    simp
  have text_ : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 r.«name» text = ok (decide (r.«name» = text)) := by
    rw [core.slice.cmp.PartialEqSlice.eq_u8]
    have : (r.«name».val.map UScalar.val = text.val.map UScalar.val) ↔ r.«name» = text :=
      ⟨fun h => Slice.ext _ _ (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) h),fun h => by rw [h]⟩
    by_cases h : r.«name» = text <;> simp [h,this]
  unfold selected_metadata.closure_4.closure.Insts.CoreOpsFunctionFnMutTupleShared10DsoRefOptionU8.call_mut
  refine (Straight.pass kind _).trans ?_
  have both : (if decide (r.kind ≠ .Needed) = true then do
      let s ← bald_resolve_types.Global.impl.name g
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 r.«name» s
    else ok false) = ok (decide (r.kind ≠ .Needed ∧ r.«name» = text)) := by
    by_cases h : r.kind = .Needed
    · simp [h]
    · rw [ite_eq_left (by simp [h])]
      refine (Straight.pass named _).trans (text_.trans ?_)
      simp [h]
  refine (Straight.pass both _).trans ((Straight.pass (x := if decide (r.kind ≠ .Needed ∧ r.«name» = text) then some r.sym_type else none) rfl _).trans ?_)
  have last : core.option.Option.filter selected_metadata.closure_4.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared14U8Bool
      (if decide (r.kind ≠ .Needed ∧ r.«name» = text) then some r.sym_type else none) () = ok (expects text r) := by
    unfold expects core.option.Option.filter
    by_cases h : r.kind ≠ .Needed ∧ r.«name» = text
    · rw [ite_eq_left (by simpa using h)]
      refine (Straight.pass (x := r.sym_type != bald_elf_types.STT_NOTYPE) rfl _).trans ?_
      by_cases k : r.sym_type = bald_elf_types.STT_NOTYPE <;> simp [h,k]
    · rw [ite_eq_right (by simpa using h),ite_eq_right (fun x => h ⟨x.1,x.2.1⟩)]
  exact (Straight.pass last _).trans rfl

private theorem type_ok (dsos : Slice (SharedObject (σ := σ))) (g : Global (σ := σ)) (text) (named : bald_resolve_types.Global.impl.name g = ok text) (id : DsoId)
    (inside : place id < dsos.val.length) :
    selected_metadata.closure_4.Insts.CoreOpsFunctionFnMutTupleShared5DsoIdOptionU8.call_mut (dsos,g) id = ok (typeOf text dsos.val[place id],(dsos,g)) := by
  obtain ⟨n,cast_,is⟩ : ∃ n : Std.Usize, bald_input_types.DsoId.index id = ok n ∧ n.val = place id := by
    refine ⟨UScalar.cast .Usize (show Std.U32 from id),rfl,?_⟩
    have := (show Std.U32 from id).hBounds
    simp [place]
  have read : Slice.index_usize dsos n = ok dsos.val[place id] := by simp [Slice.index_usize,is,inside]
  have whole := IteratorStream.slice (alloc.vec.Vec.deref dsos.val[place id].refs)
  rw [show (alloc.vec.Vec.deref dsos.val[place id].refs).val = dsos.val[place id].refs.val by simp [alloc.vec.Vec.deref]] at whole
  obtain ⟨j,ran⟩ := FindMap.on (IteratorSliceIter DsoRef) selected_metadata.closure_4.closure.Insts.CoreOpsFunctionFnMutTupleShared10DsoRefOptionU8 g (expects text)
    whole (fun r _ => expects_ok g text named r)
  refine (Straight.pass cast_ _).trans ((Straight.pass read _).trans ((Straight.pass (x := (⟨alloc.vec.Vec.deref dsos.val[place id].refs,0⟩ : core.slice.iter.Iter DsoRef)) rfl _).trans ?_))
  exact (Straight.pass ran _).trans rfl

private theorem map_reads {I P T U : Type} (it : Iterator I T) (fn : core.ops.function.FnMut P T U) (p : P) {i : I} {xs : List T}
    (reads : IteratorStream.Reads it.next i xs) : ∀ {ys : List U}, List.Forall₂ (fun x y => fn.call_mut p x = ok (y,p)) xs ys →
      IteratorStream.Reads (IteratorMap it fn).next ⟨i,p⟩ ys := by
  induction reads with
  | @nil i j stop =>
    intro ys each
    cases each
    exact .nil (j := ⟨j,p⟩) (by simp [core.iter.adapters.map.Map.next,stop])
  | @cons i j x xs step _ ih =>
    intro ys each
    cases each with
    | cons one rest => exact .cons (j := ⟨j,p⟩) (by simp [core.iter.adapters.map.Map.next,step,one]) (ih rest)

/-- What `first_definition` finds in the libraries with these places. -/
def named_in (dsos : Slice (SharedObject (σ := σ))) (has : SharedObject (σ := σ) → Option DsoSym) (ids : List DsoId) : Option (DsoId × DsoSym) :=
  ids.findSome? fun id => (dsos.val[place id]?).bind fun u => (has u).map (id,·)

/-- What `selected_metadata` does if the import has no library any more. -/
noncomputable def choose_ (dsos : Slice (SharedObject (σ := σ))) (g : Global (σ := σ)) (text : Slice Std.U8) (has : SharedObject (σ := σ) → Option DsoSym) (ids : List DsoId) :
    Result (bald_resolve_types.DynamicSource × Std.U8 × Std.U64) :=
  match named_in dsos has ids with
  | some (id,d) => do
    let s ← bald_resolve_types.DynamicSource.provider id
    let t ← bald_dso_definitions.DsoSym.import_type d
    ok (s,t,d.size)
  | none => do
    let t ← core.option.Option.unwrap_or_else selected_metadata.closure_5.Insts.CoreOpsFunctionFnOnceTupleU8
      (ids.findSome? fun id => (dsos.val[place id]?).bind (typeOf text)) g
    ok (bald_resolve_types.DynamicSource.UNRESOLVED,t,0#u64)

/-- The search as `selected_metadata` writes it. -/
def search_ (dsos : Slice (SharedObject (σ := σ))) (global : Global (σ := σ)) (retained : Slice DsoId) : Result (bald_resolve_types.DynamicSource × Std.U8 × Std.U64) := do
  let i ← core.slice.Slice.iter retained
  let retained_dsos ← Iterator.map.default (IteratorSliceIter DsoId) selected_metadata.closure_2.Insts.CoreOpsFunctionFnMutTupleShared5DsoIdPairDsoIdShared6SharedObject i dsos
  let s ← bald_resolve_types.Global.impl.name global
  let o ← bald_dynamic.first_definition (core.iter.traits.collect.IntoIterator.Blanket (IteratorMap (IteratorSliceIter DsoId)
    selected_metadata.closure_2.Insts.CoreOpsFunctionFnMutTupleShared5DsoIdPairDsoIdShared6SharedObject)) retained_dsos s
  match o with
  | none =>
    let f ← Iterator.filter.default (IteratorSliceIter DsoId) selected_metadata.closure_3.Insts.CoreOpsFunctionFnMutTupleShared7Shared5DsoIdBool i false
    let (o1,_) ← Iterator.find_map.default (IteratorFilter (IteratorSliceIter DsoId) selected_metadata.closure_3.Insts.CoreOpsFunctionFnMutTupleShared7Shared5DsoIdBool)
      selected_metadata.closure_4.Insts.CoreOpsFunctionFnMutTupleShared5DsoIdOptionU8 f (dsos,global)
    let sym_type ← core.option.Option.unwrap_or_else selected_metadata.closure_5.Insts.CoreOpsFunctionFnOnceTupleU8 o1 global
    ok (bald_resolve_types.DynamicSource.UNRESOLVED,sym_type,0#u64)
  | some p =>
    let (dso,ds) := p
    let ds1 ← bald_resolve_types.DynamicSource.provider dso
    let i1 ← bald_dso_definitions.DsoSym.import_type ds
    ok (ds1,i1,ds.size)

/-- Both functions look the libraries up with a closure of their own. -/
theorem first_exact {dsos : Slice (SharedObject (σ := σ))} {retained : Slice DsoId} {text} {has : SharedObject (σ := σ) → Option DsoSym}
    (inside : ∀ id ∈ retained.val, place id < dsos.val.length) (search : Searches dsos.val text has)
    (fn : core.ops.function.FnMut (Slice (SharedObject (σ := σ))) DsoId (DsoId × SharedObject (σ := σ)))
    (looks : ∀ x, fn.call_mut dsos x = (do let i ← bald_input_types.DsoId.index x; let u ← Slice.index_usize dsos i; ok ((x,u),dsos))) :
    bald_dynamic.first_definition (core.iter.traits.collect.IntoIterator.Blanket (IteratorMap (IteratorSliceIter DsoId) fn)) ⟨⟨retained,0⟩,dsos⟩ text =
      ok (named_in dsos has retained.val) := by
  have index (id : DsoId) : ∃ n : Std.Usize, bald_input_types.DsoId.index id = ok n ∧ n.val = place id := by
    refine ⟨UScalar.cast .Usize (show Std.U32 from id),rfl,?_⟩
    have := (show Std.U32 from id).hBounds
    simp [place]
  obtain ⟨ys,each,all⟩ : ∃ ys : List (DsoId × SharedObject (σ := σ)), List.Forall₂ (fun x y =>
      fn.call_mut dsos x = ok (y,dsos)) retained.val ys ∧
      List.Forall₂ (fun x y => y.1 = x ∧ dsos.val[place x]? = some y.2) retained.val ys := by
    clear search
    generalize retained.val = ids at inside
    induction ids with
    | nil => exact ⟨[],.nil,.nil⟩
    | cons id ids ih =>
      obtain ⟨ys,each,all⟩ := ih fun x mem => inside x (List.mem_cons_of_mem _ mem)
      have here_ := inside id (by simp)
      refine ⟨(id,dsos.val[place id]) :: ys,.cons ?_ each,.cons ⟨rfl,by simp [here_]⟩ all⟩
      obtain ⟨n,cast_,is⟩ := index id
      have read : Slice.index_usize dsos n = ok dsos.val[place id] := by simp [Slice.index_usize,is,here_]
      rw [looks]
      exact (Straight.pass cast_ _).trans ((Straight.pass read _).trans rfl)
  have ran := search _ _ _ ys (map_reads (IteratorSliceIter DsoId) fn dsos (IteratorStream.slice retained) each) (fun y mem => by
    clear each
    generalize retained.val = ids at all
    induction all with
    | nil => cases mem
    | cons one _ ih =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_of_getElem? one.2
      · exact ih mem)
  have same : ys.findSome? (fun x => (has x.2).map (x.1,·)) = retained.val.findSome? fun id => (dsos.val[place id]?).bind fun u => (has u).map (id,·) := by
    clear each ran inside
    generalize retained.val = ids at all
    induction all with
    | nil => rfl
    | cons one _ ih => rw [List.findSome?_cons,List.findSome?_cons,ih,one.2,one.1]; rfl
  exact ran.trans (congrArg ok same)

theorem search_exact {dsos : Slice (SharedObject (σ := σ))} {g : Global (σ := σ)} {retained : Slice DsoId} {text} {has : SharedObject (σ := σ) → Option DsoSym}
    (inside : ∀ id ∈ retained.val, place id < dsos.val.length) (named : bald_resolve_types.Global.impl.name g = ok text) (search : Searches dsos.val text has) :
    search_ dsos g retained = choose_ dsos g text has retained.val := by
  have ran := first_exact inside search selected_metadata.closure_2.Insts.CoreOpsFunctionFnMutTupleShared5DsoIdPairDsoIdShared6SharedObject (fun _ => rfl)
  unfold search_ choose_
  refine (Straight.pass (x := (⟨retained,0⟩ : core.slice.iter.Iter DsoId)) rfl _).trans ((Straight.pass (x := (⟨⟨retained,0⟩,dsos⟩ : core.iter.adapters.map.Map (core.slice.iter.Iter DsoId) (Slice (SharedObject (σ := σ))))) rfl _).trans ((Straight.pass named _).trans ((Straight.pass ran _).trans ?_)))
  cases named_in dsos has retained.val with
  | some p => rfl
  | none =>
    dsimp only
    have kept : IteratorStream.Reads (IteratorFilter (IteratorSliceIter DsoId) selected_metadata.closure_3.Insts.CoreOpsFunctionFnMutTupleShared7Shared5DsoIdBool).next
        ⟨⟨retained,0⟩,false⟩ retained.val := by
      have := IteratorStream.filter (IteratorSliceIter DsoId) selected_metadata.closure_3.Insts.CoreOpsFunctionFnMutTupleShared7Shared5DsoIdBool false (fun _ => true)
        (fun _ => by show ok (_,_) = _; simp) (IteratorStream.slice retained)
      rwa [List.filter_true] at this
    obtain ⟨j,found⟩ := FindMap.on _ selected_metadata.closure_4.Insts.CoreOpsFunctionFnMutTupleShared5DsoIdOptionU8 (dsos,g)
      (fun id => (dsos.val[place id]?).bind (typeOf text)) kept (fun id mem => by
        have low := inside id mem
        rw [List.getElem?_eq_getElem low]
        exact type_ok dsos g text named id low)
    exact (Straight.pass (x := (⟨⟨retained,0⟩,false⟩ : core.iter.adapters.filter.Filter (core.slice.iter.Iter DsoId) Bool)) rfl _).trans ((Straight.pass found _).trans rfl)

/-- `skipped` may be left out in front of `searched`. -/
structure Idle (dsos : Slice (SharedObject (σ := σ))) (text : Slice Std.U8) (has : SharedObject (σ := σ) → Option DsoSym) (skipped searched : List DsoId) : Prop where
  lacks : ∀ id ∈ skipped, Lacks dsos.val has id
  silent : (∀ id ∈ skipped ++ searched, Lacks dsos.val has id) → ∀ id ∈ skipped, ∀ u, dsos.val[place id]? = some u → typeOf text u = none

omit [Calls σ] in
theorem choose_same {dsos : Slice (SharedObject (σ := σ))} {g : Global (σ := σ)} {text} {has : SharedObject (σ := σ) → Option DsoSym} {skipped searched : List DsoId}
    (idle : Idle dsos text has skipped searched) : choose_ dsos g text has (skipped ++ searched) = choose_ dsos g text has searched := by
  have none_ : skipped.findSome? (fun id => (dsos.val[place id]?).bind fun u => (has u).map (id,·)) = none := by
    rw [List.findSome?_eq_none_iff]
    intro id mem
    cases at_ : dsos.val[place id]? with
    | none => rfl
    | some u => simp [idle.lacks id mem u at_]
  have same : named_in dsos has (skipped ++ searched) = named_in dsos has searched := by
    unfold named_in
    rw [List.findSome?_append,none_,Option.none_or]
  unfold choose_
  rw [same]
  cases found : named_in dsos has searched with
  | some p => rfl
  | none =>
    have quiet : skipped.findSome? (fun id => (dsos.val[place id]?).bind (typeOf text)) = none := by
      rw [List.findSome?_eq_none_iff]
      intro id mem
      cases at_ : dsos.val[place id]? with
      | none => rfl
      | some u =>
        refine idle.silent (fun x mem_ => ?_) id mem u at_
        rcases List.mem_append.mp mem_ with one | two
        · exact idle.lacks x one
        · intro w here_
          have := List.findSome?_eq_none_iff.mp found x two
          rw [here_] at this
          simpa using this
    rw [List.findSome?_append,quiet,Option.none_or]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem owner_total (source : bald_resolve_types.DynamicSource) : ∃ o, bald_resolve_types.DynamicSource.dso source = ok o := by
  unfold bald_resolve_types.DynamicSource.dso
  by_cases zero : (show Std.U32 from source) = 0#u32
  · exact ⟨none,ite_eq_left zero⟩
  · rw [ite_eq_right zero]
    have positive : 0 < (show Std.U32 from source).val := by
      by_contra no
      exact zero (UScalar.eq_of_val_eq (by simpa using no))
    obtain ⟨z,run,_,_⟩ := Straight.result (Std.U32.sub_spec (x := (show Std.U32 from source)) (y := 1#u32) (by
      rw [show (1#u32 : Std.U32).val = 1 from rfl]; omega))
    first
      | exact ⟨some z,(Straight.pass run _).trans ((Straight.pass (x := z) rfl _).trans rfl)⟩
      | exact ⟨_,(Straight.pass (x := Std.U32.wrapping_sub (show Std.U32 from source) 1#u32) rfl _).trans ((Straight.pass (x := Std.U32.wrapping_sub (show Std.U32 from source) 1#u32) rfl _).trans rfl)⟩

/-- **Bald's shorter search finds the same library, type and size as the search through all libraries that are left.** The import must not be bound to
one of the skipped libraries, unless that one is also among the others: otherwise Bald takes the whole list. -/
theorem skipping {dsos : Slice (SharedObject (σ := σ))} {g : Global (σ := σ)} {retained searched : Slice DsoId} {skipped : List DsoId} {text}
    {has : SharedObject (σ := σ) → Option DsoSym} (split_ : retained.val = skipped ++ searched.val)
    (inside : ∀ id ∈ retained.val, place id < dsos.val.length) (named : bald_resolve_types.Global.impl.name g = ok text) (search : Searches dsos.val text has)
    (idle : Idle dsos text has skipped searched.val)
    (free : ∀ source kind size weak, g.def = .Dynamic source kind size weak → (∃ id ∈ searched.val, Bound source id) ∨ ∀ id ∈ skipped, ¬ Bound source id) :
    selected_metadata dsos g searched false = selected_metadata dsos g retained false := by
  have same : search_ dsos g searched = search_ dsos g retained := by
    rw [search_exact inside named search,search_exact (fun id mem => inside id (by rw [split_]; exact List.mem_append_right _ mem)) named search,split_,choose_same idle]
  cases is : g.def with
  | Dynamic source kind size weak =>
    unfold selected_metadata
    simp only [is,Bool.false_eq_true,ite_false]
    obtain ⟨o,own⟩ := owner_total source
    rw [own]
    simp only [Std.bind_ok]
    have total (s : Slice DsoId) : ∃ b, core.option.Option.is_some_and selected_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleDsoIdBool o s = ok b := by
      cases o with
      | none => exact ⟨_,rfl⟩
      | some id => exact ⟨_,contains_ok s id⟩
    obtain ⟨b1,one⟩ := total searched
    obtain ⟨b2,two⟩ := total retained
    have equal_ : b1 = b2 := by
      rw [Bool.eq_iff_iff,retained_exact own one,retained_exact own two,split_]
      constructor
      · rintro ⟨id,mem,yes⟩; exact ⟨id,List.mem_append_right _ mem,yes⟩
      · rintro ⟨id,mem,yes⟩
        rcases List.mem_append.mp mem with no | mem
        · exact (free _ _ _ _ is).elim (fun h => h) fun h => absurd yes (h id no)
        · exact ⟨id,mem,yes⟩
    rw [one,two,equal_]
    simp only [Std.bind_ok]
    cases b2 with
    | true => rfl
    | false => exact same
  | _ =>
    unfold selected_metadata
    rw [is]
    exact same

omit [Calls σ] in
private theorem named_place {dsos : Slice (SharedObject (σ := σ))} {has : SharedObject (σ := σ) → Option DsoSym} {ids : List DsoId} :
    match named_in dsos has ids with
    | none => (∀ id ∈ ids, Lacks dsos.val has id)
    | some (id,d) => ∃ (k : Nat) (u : SharedObject (σ := σ)), ids[k]? = some id ∧ dsos.val[place id]? = some u ∧ has u = some d ∧
        ∀ j < k, ∀ x, ids[j]? = some x → Lacks dsos.val has x := by
  have lacks (id : DsoId) (no : ((dsos.val[place id]?).bind fun u => (has u).map (id,·)) = none) : Lacks dsos.val has id := by
    intro u at_
    rw [at_] at no
    simpa using no
  cases found : named_in dsos has ids with
  | none => exact fun id mem => lacks id (List.findSome?_eq_none_iff.mp found id mem)
  | some r =>
    obtain ⟨id,d⟩ := r
    obtain ⟨before,x,after,is,own,early⟩ := List.findSome?_eq_some_iff.mp found
    cases at_ : dsos.val[place x]? with
    | none => rw [at_] at own; cases own
    | some u =>
      rw [at_] at own
      obtain ⟨d',yes,same⟩ := Option.map_eq_some_iff.mp own
      cases same
      refine ⟨before.length,u,by simp [is],at_,yes,fun j less x here => lacks x (early x ?_)⟩
      rw [is,List.getElem?_append_left less] at here
      exact List.mem_of_getElem? here

omit [Calls σ] in
/-- The search gives the first library that has the name. -/
theorem choose_takes {dsos : Slice (SharedObject (σ := σ))} {g : Global (σ := σ)} {text} {has : SharedObject (σ := σ) → Option DsoSym} {ids : List DsoId} {out}
    (inside : ∀ id ∈ ids, place id < dsos.val.length) (few : dsos.val.length < 2^32) (ran : choose_ dsos g text has ids = ok out) : Takes dsos.val has ids out := by
  have what := named_place (dsos := dsos) (has := has) (ids := ids)
  unfold choose_ at ran
  cases found : named_in dsos has ids with
  | none =>
    rw [found] at ran what
    obtain ⟨t,_,ran⟩ := step_of ran
    cases ParseRun.same ran
    exact .inl ⟨by simp [bald_resolve_types.DynamicSource.UNRESOLVED],rfl,what⟩
  | some r =>
    obtain ⟨id,d⟩ := r
    rw [found] at ran what
    obtain ⟨k,u,at_,lib,yes,early⟩ := what
    obtain ⟨s,one,ran⟩ := step_of ran
    obtain ⟨t,two,ran⟩ := step_of ran
    cases ParseRun.same ran
    have low := inside id (List.mem_of_getElem? at_)
    exact .inr ⟨k,id,u,d,at_,lib,yes,source_exact one (by omega),by rw [type_exact two],early⟩

/-- Whether Bald is to look at the skipped libraries, too: the import is bound to one of them, and the first of the others is another one. -/
theorem behind_ok (rest front : Slice DsoId) (i : DsoId) :
    settled_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleDsoIdBool.call_once (rest,front) i = ok (decide (rest.val.head? ≠ some i ∧ i ∈ front.val)) := by
  have other : core.option.Option.is_none_or settled_metadata.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared7DsoIdBool rest.val.head? i =
      ok (decide (rest.val.head? ≠ some i)) := by
    cases rest.val.head? with
    | none => simp [core.option.Option.is_none_or]
    | some first =>
      refine (Straight.pass (x := decide (first = i)) rfl _).trans ?_
      by_cases h : first = i <;> simp [h]
  have both : settled_metadata.closure.Insts.CoreOpsFunctionFnTupleDsoIdBool.call (rest,front) i = ok (decide (rest.val.head? ≠ some i ∧ i ∈ front.val)) := by
    refine (Straight.pass (x := rest.val.head?) rfl _).trans ((Straight.pass other _).trans ?_)
    by_cases h : rest.val.head? = some i
    · simp [h]
    · rw [ite_eq_left (by simp [h])]
      exact (contains_ok front i).trans (by simp [h])
  refine (Straight.pass (x := (decide (rest.val.head? ≠ some i ∧ i ∈ front.val),((rest,front) : Slice DsoId × Slice DsoId))) ?_ _).trans rfl
  exact (Straight.pass both _).trans rfl

/-- What `settled_metadata` comes down to for an import: either it has found the library already, or it asks `selected_metadata` about all libraries that are left. -/
private theorem reduced {dsos : Slice (SharedObject (σ := σ))} {g : Global (σ := σ)} {retained : Slice DsoId} {reordered : Bool} {n : Std.Usize} {text source kind size weak out}
    {has : SharedObject (σ := σ) → Option DsoSym} (inside : ∀ id ∈ retained.val, place id < dsos.val.length) (few : dsos.val.length < 2^32)
    (is : g.def = .Dynamic source kind size weak) (named : bald_resolve_types.Global.impl.name g = ok text) (search : Searches dsos.val text has)
    (short : n.val ≤ retained.val.length) (idle : Idle dsos text has (retained.val.take n.val) (retained.val.drop n.val))
    (ran : settled_metadata dsos g (retained,reordered) n false = ok out) :
    Takes dsos.val has retained.val out ∨ selected_metadata dsos g retained false = ok out ∧ (reordered = false ∨ ∀ id ∈ retained.val, Lacks dsos.val has id) := by
  unfold settled_metadata at ran
  replace ran := show Std.bind _ _ = ok out from ran
  obtain ⟨list,pick,ran⟩ := step_of ran
  -- Bald takes the whole list, or leaves out the first `n` libraries. Then it isn't bound to one of these, or that one is also among the others.
  have choice : list = retained ∨ list.val = retained.val.drop n.val ∧
      ((∃ id ∈ list.val, Bound source id) ∨ ∀ id ∈ retained.val.take n.val, ¬ Bound source id) := by
    by_cases zero : n = 0#usize
    · rw [ite_eq_right (by simp [zero])] at pick
      exact .inl (ParseRun.same pick).symm
    rw [ite_eq_left (by simpa using zero)] at pick
    obtain ⟨⟨front,rest⟩,cut,pick⟩ := step_of pick
    have parts : front.val = retained.val.take n.val ∧ rest.val = retained.val.drop n.val := by
      unfold core.slice.Slice.split_at at cut
      rw [dite_eq_left (show n ≤ retained.length by simpa using short)] at cut
      cases ParseRun.same cut
      exact ⟨by rw [Slice.from_val,List.splitAt_eq],by rw [Slice.from_val,List.splitAt_eq]⟩
    simp only [is] at pick
    obtain ⟨b,there,pick⟩ := step_of pick
    cases b with
    | true => exact .inl (ParseRun.same pick).symm
    | false =>
      cases ParseRun.same pick
      refine .inr ⟨parts.2,?_⟩
      rw [← parts.1]
      obtain ⟨o,own,there⟩ := step_of there
      obtain ⟨b,asks,there⟩ := step_of there
      cases b with
      | true => cases ParseRun.same there
      | false =>
        cases o with
        | none => exact .inr fun id mem yes => by have := (retained_exact own (show _ = ok false from rfl)).mpr ⟨id,mem,yes⟩; cases this
        | some i =>
          have at_ (s : Slice DsoId) : i ∈ s.val ↔ ∃ id ∈ s.val, Bound source id := by
            have := retained_exact own (contains_ok s i)
            rwa [decide_eq_true_eq] at this
          have both := behind_ok list front i
          have := ParseRun.same (both.symm.trans asks)
          rw [decide_eq_false_iff_not,not_and] at this
          by_cases first : list.val.head? = some i
          · exact .inl ((at_ list).mp (List.mem_of_head? first))
          · exact .inr fun id mem yes => this first ((at_ front).mpr ⟨id,mem,yes⟩)
  have split_ : retained.val = retained.val.take n.val ++ retained.val.drop n.val := (List.take_append_drop _ _).symm
  have within : ∀ id ∈ list.val, id ∈ retained.val := by
    rcases choice with rfl | ⟨rest,_⟩
    · exact fun _ h => h
    · rw [rest]; exact fun _ h => List.mem_of_mem_drop h
  have same : choose_ dsos g text has list.val = choose_ dsos g text has retained.val := by
    rcases choice with rfl | ⟨rest,_⟩
    · rfl
    · conv_rhs => rw [split_]
      rw [rest]
      exact (choose_same idle).symm
  have chosen : selected_metadata dsos g list false = ok out → selected_metadata dsos g retained false = ok out := by
    intro run
    rcases choice with rfl | ⟨rest,free⟩
    · exact run
    · rw [← skipping (by rw [rest]; exact split_) inside named search (by rw [rest]; exact idle) (fun s k z w eq => by
        rw [is] at eq; cases eq
        exact free)]
      exact run
  simp only [is] at ran
  cases reordered with
  | false => exact .inr ⟨chosen ran,.inl rfl⟩
  | true =>
    obtain ⟨b,dynamic,ran⟩ := step_of ran
    cases ParseRun.same (show ok true = ok b from dynamic)
    obtain ⟨i,start,ran⟩ := step_of ran
    cases ParseRun.same (show ok _ = ok i from start)
    obtain ⟨i,maps,ran⟩ := step_of ran
    cases ParseRun.same (show ok _ = ok i from maps)
    obtain ⟨t,again,ran⟩ := step_of ran
    cases ParseRun.same (named.symm.trans again)
    obtain ⟨o,found,ran⟩ := step_of ran
    cases ParseRun.same ((first_exact (fun id mem => inside id (within id mem)) search
      settled_metadata.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5DsoIdPairDsoIdShared6SharedObject (fun _ => rfl)).symm.trans found)
    cases which : named_in dsos has list.val with
    | some r =>
      refine .inl (choose_takes inside few (g := g) (text := text) (same.symm.trans ?_))
      unfold choose_
      rw [which] at ran ⊢
      exact ran
    | none =>
      rw [which] at ran
      have none_ := named_place (dsos := dsos) (has := has) (ids := list.val)
      rw [which] at none_
      have gone : ∀ id ∈ retained.val, Lacks dsos.val has id := by
        rcases choice with rfl | ⟨rest,_⟩
        · exact none_
        · intro id mem
          rw [split_] at mem
          rcases List.mem_append.mp mem with one | two
          · exact idle.lacks id one
          · exact none_ id (by rw [rest]; exact two)
      exact .inr ⟨chosen ran,.inr gone⟩

/-- **The library of an import after `--as-needed`**, as `effective_dynamic` asks for it. The import was bound to the first library of the link that has the name.
Now it goes to the first one that has it among those that are left, in the order in which they are loaded. Bald may leave out the first `n` of them, of which
`skipped` in [MentionedLibraries](MentionedLibraries.lean) speaks. Unless `reordered` is set, those that are left have to be in the order of the link. -/
theorem settles {dsos : Slice (SharedObject (σ := σ))} {g : Global (σ := σ)} {retained : Slice DsoId} {reordered : Bool} {n : Std.Usize} {text source kind size weak out}
    {has : SharedObject (σ := σ) → Option DsoSym} (inside : ∀ id ∈ retained.val, place id < dsos.val.length) (few : dsos.val.length < 2^32)
    (is : g.def = .Dynamic source kind size weak) (named : bald_resolve_types.Global.impl.name g = ok text) (search : Searches dsos.val text has)
    (short : n.val ≤ retained.val.length) (idle : Idle dsos text has (retained.val.take n.val) (retained.val.drop n.val))
    (order : reordered = false → retained.val.Pairwise fun a b => place a < place b)
    (bound : ∃ id u d, Bound source id ∧ dsos.val[place id]? = some u ∧ has u = some d ∧ (kind,size) = (importType d,d.size) ∧
      ∀ x : DsoId, place x < place id → Lacks dsos.val has x)
    (ran : settled_metadata dsos g (retained,reordered) n false = ok out) : Takes dsos.val has retained.val out := by
  rcases reduced inside few is named search short idle ran with done_ | ⟨run,same | gone⟩
  · exact done_
  · exact settled inside few is named search (order same) bound run
  · -- No library that is left has the name, so the one that the import was bound to is gone.
    refine (reselected inside few is named search run).2 fun id mem yes => ?_
    obtain ⟨id',u,d,own',lib,has_,_⟩ := bound
    have : id = id' := UScalar.eq_of_val_eq (show place id = place id' by unfold Bound at yes own'; omega)
    subst this
    rw [gone id mem u lib] at has_
    cases has_

/-- An import that no library defined when names were bound: it goes to the first library that is left and has the name, too,
or stays open. In a shared library, such a name may already be an import from no library. -/
theorem settles_open {dsos : Slice (SharedObject (σ := σ))} {g : Global (σ := σ)} {retained : Slice DsoId} {reordered : Bool} {n : Std.Usize} {text out}
    {has : SharedObject (σ := σ) → Option DsoSym} (inside : ∀ id ∈ retained.val, place id < dsos.val.length) (few : dsos.val.length < 2^32)
    (is : g.def = .WeakUndef ∨ g.def = .DeferredUndef ∨ ∃ source kind size weak, g.def = .Dynamic source kind size weak ∧ ∀ id, ¬ Bound source id) (named : bald_resolve_types.Global.impl.name g = ok text) (search : Searches dsos.val text has)
    (short : n.val ≤ retained.val.length) (idle : Idle dsos text has (retained.val.take n.val) (retained.val.drop n.val))
    (ran : settled_metadata dsos g (retained,reordered) n false = ok out) : Takes dsos.val has retained.val out := by
  rw [← or_assoc] at is
  rcases is with is | ⟨source,kind,size,weak,is,free⟩
  swap
  · rcases reduced inside few is named search short idle ran with done_ | ⟨run,_⟩
    · exact done_
    · exact (reselected inside few is named search run).2 fun id _ => free id
  have split_ : retained.val = retained.val.take n.val ++ retained.val.drop n.val := (List.take_append_drop _ _).symm
  unfold settled_metadata at ran
  replace ran := show Std.bind _ _ = ok out from ran
  obtain ⟨list,pick,ran⟩ := step_of ran
  have choice : list = retained ∨ list.val = retained.val.drop n.val := by
    by_cases zero : n = 0#usize
    · rw [ite_eq_right (by simp [zero])] at pick
      exact .inl (ParseRun.same pick).symm
    rw [ite_eq_left (by simpa using zero)] at pick
    obtain ⟨⟨front,rest⟩,cut,pick⟩ := step_of pick
    have parts : rest.val = retained.val.drop n.val := by
      unfold core.slice.Slice.split_at at cut
      rw [dite_eq_left (show n ≤ retained.length by simpa using short)] at cut
      cases ParseRun.same cut
      rw [Slice.from_val,List.splitAt_eq]
    obtain ⟨b,_,pick⟩ := step_of pick
    cases b with
    | true => exact .inl (ParseRun.same pick).symm
    | false => exact .inr (by rw [← ParseRun.same pick]; exact parts)
  have within : ∀ id ∈ list.val, id ∈ retained.val := by
    rcases choice with rfl | rest
    · exact fun _ h => h
    · rw [rest]; exact fun _ h => List.mem_of_mem_drop h
  have same : choose_ dsos g text has list.val = choose_ dsos g text has retained.val := by
    rcases choice with rfl | rest
    · rfl
    · conv_rhs => rw [split_]
      rw [rest]
      exact (choose_same idle).symm
  have plain : search_ dsos g list = ok out := by
    rcases is with is | is <;> simp only [is] at ran
    all_goals
      have run : selected_metadata dsos g list false = ok out := by
        cases reordered with
        | false => exact ran
        | true =>
          obtain ⟨b,no,ran⟩ := step_of ran
          cases ParseRun.same (show ok false = ok b from no)
          exact ran
      unfold selected_metadata at run
      rw [is] at run
      exact run
  rw [search_exact (fun id mem => inside id (within id mem)) named search,same] at plain
  exact choose_takes inside few plain

#print axioms search_exact
#print axioms choose_same
#print axioms skipping
#print axioms choose_takes
#print axioms settles
#print axioms settles_open
end bald_dso_selection_policy
