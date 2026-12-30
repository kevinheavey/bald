import GrownReplay

/-! In LLD mode, tentative storage grows to the size of each library's variable of its name, or gives way to the first library. This is the whole function. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_resolve_dso_commons
open bald_dso_definitions (DsoSym)
open bald_dynamic (SharedObject)
open bald_resolve_types (Global Definition PositionalHistory Resolution)
open bald_input_types (GlobalId ObjectFile)
open bald_version_script (VersionScript)
open GrownEvents
open ForLoops (over left reads reads_vec)
variable {σ : Type} [Foreign σ] [Calls σ]

def isCommon (g : Global (σ := σ)) : Bool := match g.def with | .Common .. => true | _ => false

omit [Calls σ] in
theorem isCommon_iff (g : Global (σ := σ)) : isCommon g = true ↔ ∃ s a, g.def = .Common s a := by unfold isCommon; cases g.def <;> simp

omit [Calls σ] in
/-- The numbers of the names with tentative storage, in order. -/
theorem commons_exact {par : bald_par.Par} {globals : alloc.vec.Vec (Global (σ := σ))} {i e n ml f m} {commons : alloc.vec.Vec Std.Usize}
    (h1 : bald_par.Par.iter (rayon.iter.IntoParallelRefIterator.Blanket (SharedDataVec.Insts.RayonIterIntoParallelIteratorIterSharedDataT (Global (σ := σ)))) par globals = ok i)
    (h2 : rayon.iter.IndexedParallelIterator.enumerate.default (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Global (σ := σ))) i = ok e)
    (h3 : rayon.iter.IndexedParallelIterator.with_min_len.default (rayon.iter.enumerate.Enumerate.Insts.RayonIterIndexedParallelIteratorPairUsizeClause0_Clause0_Item
      (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Global (σ := σ)))) e n = ok ml)
    (h4 : rayon.iter.ParallelIterator.filter.default (rayon.iter.len.MinLen.Insts.RayonIterParallelIterator
      (rayon.iter.enumerate.Enumerate.Insts.RayonIterIndexedParallelIteratorPairUsizeClause0_Clause0_Item
      (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Global (σ := σ)))))
      lld.grow.closure.Insts.CoreOpsFunctionFnTupleShared11PairUsizeShared9GlobalBool ml () = ok f)
    (h5 : rayon.iter.ParallelIterator.map.default (rayon.iter.filter.Filter.Insts.RayonIterParallelIterator (rayon.iter.len.MinLen.Insts.RayonIterParallelIterator
      (rayon.iter.enumerate.Enumerate.Insts.RayonIterIndexedParallelIteratorPairUsizeClause0_Clause0_Item
      (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Global (σ := σ)))))
      lld.grow.closure.Insts.CoreOpsFunctionFnTupleShared11PairUsizeShared9GlobalBool)
      lld.grow.closure_1.Insts.CoreOpsFunctionFnTuplePairUsizeShared9GlobalUsize f () = ok m)
    (h6 : rayon.iter.ParallelIterator.collect.default (rayon.iter.map.Map.Insts.RayonIterParallelIterator (rayon.iter.filter.Filter.Insts.RayonIterParallelIterator
      (rayon.iter.len.MinLen.Insts.RayonIterParallelIterator (rayon.iter.enumerate.Enumerate.Insts.RayonIterIndexedParallelIteratorPairUsizeClause0_Clause0_Item
      (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Global (σ := σ)))))
      lld.grow.closure.Insts.CoreOpsFunctionFnTupleShared11PairUsizeShared9GlobalBool)
      lld.grow.closure_1.Insts.CoreOpsFunctionFnTuplePairUsizeShared9GlobalUsize) (alloc.vec.Vec.Insts.RayonIterFromParallelIterator Std.Usize) m = ok commons) :
    (commons.val.map (·.val)).Nodup ∧ ∀ k, k ∈ commons.val.map (·.val) ↔ ∃ g, globals.val[k]? = some g ∧ isCommon g = true := by
  cases same h1
  cases same h2
  cases same h3
  cases same h4
  cases same h5
  have base : ParLaws.Gives (rayon.slice.Iter.Insts.RayonIterParallelIteratorSharedDataT (Global (σ := σ))) ⟨par,globals.slice⟩ globals.val := ParLaws.gives_iter par globals.slice
  have long : globals.val.length ≤ Std.Usize.max := globals.property
  obtain ⟨xs,num,items,places⟩ := ParLaws.numbered_ok globals.val 0 (by omega)
  have two : ParLaws.Gives (rayon.iter.len.MinLen.Insts.RayonIterParallelIterator (rayon.iter.enumerate.Enumerate.Insts.RayonIterIndexedParallelIteratorPairUsizeClause0_Clause0_Item
      (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Global (σ := σ))))) ⟨⟨⟨par,globals.slice⟩⟩⟩ xs :=
    ParLaws.gives_enumerate (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Global (σ := σ))) base num
  have three := ParLaws.gives_filter lld.grow.closure.Insts.CoreOpsFunctionFnTupleShared11PairUsizeShared9GlobalBool () two
    (ParLaws.chosen_ok (g := fun x : Std.Usize × Global (σ := σ) => isCommon x.2) fun x _ => by obtain ⟨i,g⟩ := x; obtain ⟨_,_,d,_,_,_,_,_,_,_,_⟩ := g; cases d <;> rfl)
  have four := ParLaws.collect_map three lld.grow.closure_1.Insts.CoreOpsFunctionFnTuplePairUsizeShared9GlobalUsize () h6
  have list := same ((ParLaws.each_pure (lld.grow.closure_1.Insts.CoreOpsFunctionFnTuplePairUsizeShared9GlobalUsize (σ := σ).call ()) (fun x => x.1) _ fun x _ => rfl).symm.trans four)
  have pairs_ : ∀ k g, (∃ i : Std.Usize, i.val = k ∧ (i,g) ∈ xs) ↔ globals.val[k]? = some g := by
    intro k g
    have at_ : ∀ j : Nat, (xs[j]?).map (fun x => (x.1.val,x.2)) = (globals.val[j]?).map (j,·) := by
      intro j
      have a := congrArg (·[j]?) items
      have b := congrArg (·[j]?) places
      simp only [List.getElem?_map] at a b
      cases x : xs[j]? with
      | none => rw [x] at a; rw [← a]; rfl
      | some x' =>
        rw [x] at a b
        rw [← a]
        have lt : j < globals.val.length := by
          have := (List.getElem?_eq_some_iff.mp x).1
          rwa [← items,List.length_map]
        rw [List.getElem?_range' lt] at b
        simp only [Option.map_some,Option.some.injEq,Nat.zero_add,Nat.one_mul] at b
        simp [b]
    constructor
    · rintro ⟨i,rfl,mem⟩
      obtain ⟨j,at_j⟩ := List.mem_iff_getElem?.mp mem
      have := at_ j
      rw [at_j] at this
      cases h : globals.val[j]? with
      | none => rw [h] at this; cases this
      | some y => rw [h] at this; simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at this; rw [this.1,h,this.2]
    · intro h
      have := at_ k
      rw [h] at this
      cases x : xs[k]? with
      | none => rw [x] at this; cases this
      | some y =>
        rw [x] at this
        simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at this
        exact ⟨y.1,this.1,by rw [← this.2]; exact List.mem_of_getElem? x⟩
  rw [← list,List.map_map]
  constructor
  · have whole : (xs.map fun x => x.1.val).Nodup := by rw [places]; exact List.nodup_range'
    exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) whole
  · intro k
    simp only [List.mem_map,List.mem_filter,Function.comp]
    constructor
    · rintro ⟨x,⟨mem,yes⟩,rfl⟩; exact ⟨x.2,(pairs_ _ _).mp ⟨x.1,rfl,mem⟩,yes⟩
    · rintro ⟨g,at_,yes⟩
      obtain ⟨i,is,mem⟩ := (pairs_ _ _).mpr at_
      exact ⟨(i,g),⟨mem,yes⟩,is⟩

theorem recorded_exact {gave : alloc.vec.Vec GlobalId} {h h' : alloc.vec.Vec PositionalHistory} {r r' : alloc.vec.Vec GlobalId} (ran : lld.grow_loop2 gave h r = ok (h',r')) :
    h'.val = h.val ++ gave.val.map (.CommonDefinition · 0#u8) ∧ r'.val = r.val ++ gave.val := by
  unfold lld.grow_loop2 at ran
  refine over (rem := fun v => alloc.vec.Vec.val v) (inv := fun seen (s : alloc.vec.Vec PositionalHistory × alloc.vec.Vec GlobalId) =>
      s.1.val = h.val ++ seen.map (.CommonDefinition · 0#u8) ∧ s.2.val = r.val ++ seen)
    (post := fun s => s.1.val = h.val ++ gave.val.map (.CommonDefinition · 0#u8) ∧ s.2.val = r.val ++ gave.val) ran (by simp) ?_
  rintro seen it ⟨a,b⟩ s cut ⟨one,two⟩ run
  unfold lld.grow_loop2.body at run
  obtain ⟨⟨o,it'⟩,took,run⟩ := bound run
  have step := reads_vec _ _ _ took
  cases o with
  | none => cases same run; exact ⟨step,id⟩
  | some k =>
    obtain ⟨a',p1,run⟩ := bound run
    obtain ⟨b',p2,run⟩ := bound run
    cases same run
    exact ⟨_,step,by rw [pushed _ p1,one]; simp,by rw [pushed _ p2,two]; simp⟩

/-- The events of a name: the libraries that define it and the symbols of the objects. -/
def eventsOf (defs : SharedObject (σ := σ) → Option DsoSym) (us : List (SharedObject (σ := σ))) (files : List (ObjectFile (σ := σ))) (numbers : List (Slice GlobalId))
    (ranks : bald_layout_dyn_demand.ranks.InputRanks) (k : GlobalId) : List (Nat × Nat × lld.Event) :=
  us.zipIdx.filterMap (libraryEvent defs ranks.dsos) ++ files.zipIdx.flatMap (fileEvents numbers ranks.files k)

/-- What becomes of the storage `g` with the number `k`. -/
structure Outcome (defs : Slice Std.U8 → SharedObject (σ := σ) → Option DsoSym) (aligns : SharedObject (σ := σ) → DsoSym → Nat) (us : List (SharedObject (σ := σ)))
    (files : List (ObjectFile (σ := σ))) (ranks : bald_layout_dyn_demand.ranks.InputRanks) (script : Option (VersionScript (σ := σ))) (r r' : Resolution (σ := σ)) (gave : List GlobalId)
    (k : GlobalId) (g : Global (σ := σ)) (n : Slice Std.U8) (g1 : Global (σ := σ)) : Prop where
  named : bald_resolve_types.Global.impl.name g = ok n
  settled : Settled defs aligns us script (¬Interrupted r.positional_history.val r.globals.val k) n g g1
  /-- The names that a library supplies are noted, so that the output asks for them. -/
  noted : k ∈ gave ↔ Gave g g1
  free : ¬Interrupted r.positional_history.val r.globals.val k → r'.globals.val[k.val]? = some g1
  /-- A weak definition stood before the storage: the size is that of the events in their order. -/
  replayed : Interrupted r.positional_history.val r.globals.val k → r'.globals.val[k.val]? = some (resized (replay (eventsOf (defs n) us files r.file_globals.val ranks k)) g1)

open Classical in
/-- **What `lld::grow` does**: `Outcome` for each name with tentative storage, and nothing for the others. -/
theorem grow_exact {defs : Slice Std.U8 → SharedObject (σ := σ) → Option DsoSym} {aligns} (told : Told defs aligns) {par : bald_par.Par} {r r' : Resolution (σ := σ)} {back}
    {us : Slice (SharedObject (σ := σ))} {files : Slice (ObjectFile (σ := σ))} {ranks} {script} (few : us.val.length < 2^32) (small : r.globals.val.length ≤ 2^32)
    (ran : lld.grow par r us files ranks script = ok (r',back)) :
    ∃ gave : List GlobalId, r' = {r with globals := r'.globals, positional_history := r'.positional_history, strong_dynamic_references := r'.strong_dynamic_references} ∧
      r'.globals.val.length = r.globals.val.length ∧ r'.strong_dynamic_references.val = r.strong_dynamic_references.val ++ gave ∧
      r'.positional_history.val = r.positional_history.val ++ gave.map (.CommonDefinition · 0#u8) ∧
      (∀ i : Nat, (∀ g, r.globals.val[i]? = some g → isCommon g = false) → r'.globals.val[i]? = r.globals.val[i]?) ∧
      ∀ (k : GlobalId) g, r.globals.val[k.val]? = some g → isCommon g = true → ∃ n g1, Outcome defs aligns us.val files.val ranks script r r' gave k g n g1 := by
  unfold lld.grow at ran
  obtain ⟨m,h0,ran⟩ := bound ran
  cases same h0
  obtain ⟨it0,h0,ran⟩ := bound ran
  cases same h0
  obtain ⟨m0,h0,ran⟩ := bound ran
  obtain ⟨once,starts⟩ := interrupted_exact h0
  replace starts : ∀ k, heard m0 k = if Interrupted r.positional_history.val r.globals.val k then some [] else none := by
    rwa [show r.positional_history.deref.val = r.positional_history.val by simp [alloc.vec.Vec.deref]] at starts
  obtain ⟨_,h1,ran⟩ := bound ran
  obtain ⟨_,h2,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,h3,ran⟩ := bound ran
  obtain ⟨_,h4,ran⟩ := bound ran
  obtain ⟨_,h5,ran⟩ := bound ran
  obtain ⟨commons,h6,ran⟩ := bound ran
  obtain ⟨distinct,which⟩ := commons_exact h1 h2 h3 h4 h5 h6
  obtain ⟨it1,h7,ran⟩ := bound ran
  cases same h7
  obtain ⟨⟨v,m1,gave⟩,h8,ran⟩ := bound ran
  have walked := walk_exact told few small once distinct h8
  obtain ⟨it2,h9,ran⟩ := bound ran
  cases same h9
  obtain ⟨⟨history,strong⟩,h10,ran⟩ := bound ran
  obtain ⟨past,asked⟩ := recorded_exact h10
  -- Every name with storage was seen, and only those.
  have seen {k : GlobalId} {g} (at_ : r.globals.val[k.val]? = some g) (yes : isCommon g = true) : k.val ∈ commons.val.map (·.val) := (which _).mpr ⟨g,at_,yes⟩
  have others {i : Nat} (no : ∀ g, r.globals.val[i]? = some g → isCommon g = false) : i ∉ commons.val.map (·.val) := by
    intro mem
    obtain ⟨g,at_,yes⟩ := (which _).mp mem
    rw [no g at_] at yes; cases yes
  have before_ (k : GlobalId) : heard m0 k = none ↔ ¬Interrupted r.positional_history.val r.globals.val k := by
    rw [starts]
    split
    · rename_i yes; exact ⟨fun h => (by cases h),fun no => absurd yes no⟩
    · rename_i no; exact ⟨fun _ => no,fun _ => rfl⟩
  obtain ⟨b,empty,ran⟩ := bound ran
  have empty : m1.entries.isEmpty = b := same empty
  cases b with
  | true =>
    cases same ran
    refine ⟨gave.val,rfl,walked.long,asked,past,fun i no => walked.waits i (others no),fun k g at_ yes => ?_⟩
    obtain ⟨g0,n,g1,at0,named,now,settled,events,noted⟩ := walked.done_ k (seen at_ yes)
    cases Option.some.inj (at0.symm.trans at_)
    refine ⟨n,g1,named,by rw [← before_]; exact settled,noted,fun _ => now,fun interrupted => ?_⟩
    -- Then the map would have the name.
    obtain ⟨s,a,is⟩ := (isCommon_iff _).mp yes
    obtain ⟨l,h,_⟩ := events [] (by rw [starts,ite_eq_left interrupted]) s a is
    have : m1.entries = [] := List.isEmpty_iff.mp empty
    simp [heard,this] at h
  | false =>
    obtain ⟨_,iter1,ran⟩ := bound ran
    obtain ⟨_,iter2,ran⟩ := bound ran
    cases same iter1
    cases same iter2
    obtain ⟨m2,files_,ran⟩ := bound ran
    obtain ⟨once2,grew⟩ := files_exact walked.once files_
    obtain ⟨es,iter3,ran⟩ := bound ran
    obtain ⟨v3,all,ran⟩ := bound ran
    have perm : es.Perm m2.entries := by cases same iter3; exact (core.slice.Slice.ties m2.entries).property
    obtain ⟨long,yes_,no_⟩ := replayed_exact once2 perm all
    cases same ran
    have silent {k : GlobalId} (h : heard m0 k = none) : heard m2 k = none := (grew k).1 (walked.none_ k h)
    refine ⟨gave.val,rfl,long.trans walked.long,asked,past,fun i no => ?_,fun k g at_ yes => ?_⟩
    · refine (no_ i fun k is => silent ?_).trans (walked.waits i (others no))
      rw [before_]
      rintro ⟨_,g,s,a,at_,com⟩
      have := no g (is ▸ at_)
      rw [(isCommon_iff g).mpr ⟨s,a,com⟩] at this; cases this
    · obtain ⟨g0,n,g1,at0,named,now,settled,events,noted⟩ := walked.done_ k (seen at_ yes)
      cases Option.some.inj (at0.symm.trans at_)
      refine ⟨n,g1,named,by rw [← before_]; exact settled,noted,fun free => ?_,fun interrupted => ?_⟩
      · refine (no_ k.val fun j is => ?_).trans now
        cases (UScalar.eq_of_val_eq is : j = k)
        exact silent ((before_ _).mpr free)
      · obtain ⟨s,a,is⟩ := (isCommon_iff _).mp yes
        obtain ⟨l,h,l_⟩ := events [] (by rw [starts,ite_eq_left interrupted]) s a is
        obtain ⟨l2,h2,l2_⟩ := (grew k).2 _ h
        rw [yes_ k _ h2,now]
        simp [eventsOf,l_,l2_]

#print axioms commons_exact
#print axioms recorded_exact
#print axioms grow_exact
end bald_resolve_dso_commons
