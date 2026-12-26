import IfuncSlots
/-! The slots of the IFUNCs that the files use: names with one resolver share a slot. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases
set_option linter.unusedSimpArgs false
namespace IfuncSlots
open MapLooks
open bald_got_key (GotTarget)
open bald_iplt_table (IpltTable IpltSlotId)
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- The place of a resolver: its file, section and offset. -/
abbrev Place := bald_input_types.FileId × Option bald_input_types.SectionId × Std.U64

theorem place_eq (a b : Place) : (TupleVUT.Insts.CoreCmpEq bald_input_types.FileId.Insts.CoreCmpEq (core.option.Option.Insts.CoreCmpEq bald_input_types.SectionId.Insts.CoreCmpEq)
    core.cmp.EqU64).partialEqInst.eq a b = ok (decide (a = b)) := by
  obtain ⟨a,s,x⟩ := a
  obtain ⟨b,r,y⟩ := b
  show core.tuple.PartialEqTriple.eq .. = _
  by_cases f : a = b <;> cases s <;> cases r <;>
    simp [core.tuple.PartialEqTriple.eq,core.tuple.PartialEqPair.eq,core.option.PartialEqOption.eq,bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,
      bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId.eq,f]
  split <;> simp [*]

/-- Two names are one IFUNC if their resolvers have one place. -/
def Same (place : GotTarget → Option Place) (a b : GotTarget) : Prop := a = b ∨ ∃ p, place a = some p ∧ place b = some p

theorem Same.refl {place} (a : GotTarget) : Same place a a := .inl rfl
theorem Same.symm {place} {a b : GotTarget} : Same place a b → Same place b a := by
  rintro (rfl | ⟨p,x,y⟩)
  · exact .inl rfl
  · exact .inr ⟨p,y,x⟩
theorem Same.trans {place} {a b c : GotTarget} : Same place a b → Same place b c → Same place a c := by
  rintro (rfl | ⟨p,x,y⟩) (rfl | ⟨q,z,w⟩)
  · exact .inl rfl
  · exact .inr ⟨q,z,w⟩
  · exact .inr ⟨p,x,y⟩
  · obtain rfl : p = q := by rw [y] at z; exact Option.some.inj z
    exact .inr ⟨p,x,w⟩

/-- Names have the same slot exactly if they are one IFUNC, and `places` has the slot of each place. -/
structure Shared (place : GotTarget → Option Place) (t : IpltTable) (places : std.collections.hash.map.HashMap Place IpltSlotId) : Prop where
  stubs : Stubs (Same place) t
  whole : ∀ k s p, look t.slots k = some s → place k = some p → look places p = some s
  real : ∀ p s, look places p = some s → ∃ j, t.keys.val[s.val]? = some j ∧ place j = some p

/-- All names of one IFUNC have one slot. -/
theorem Shared.one {place t places} (h : Shared place t places) {a b : GotTarget} (same : Same place a b) (x : look t.slots a ≠ none) (y : look t.slots b ≠ none) :
    look t.slots a = look t.slots b := by
  rcases same with rfl | ⟨p,l,m⟩
  · rfl
  obtain ⟨s,x⟩ := Option.ne_none_iff_exists'.1 x
  obtain ⟨r,y⟩ := Option.ne_none_iff_exists'.1 y
  rw [x,y,← h.whole a s p x l,← h.whole b r p y m]

/-- What a table gains from some names. -/
structure Gains (t u : IpltTable) (names : List GotTarget) : Prop where
  all : ∀ k ∈ names, look u.slots k ≠ none
  old : ∀ k s, look t.slots k = some s → look u.slots k = some s
  extra : ∀ k, look u.slots k ≠ none → look t.slots k ≠ none ∨ k ∈ names
  size : u.keys.val.length ≤ t.keys.val.length + names.length
  entries : u.slots.entries.length ≤ t.slots.entries.length + names.length
  canonical : u.canonical = t.canonical
  resolver : u.resolver_words = t.resolver_words

theorem Gains.nothing (t : IpltTable) : Gains t t [] := ⟨by simp,fun _ _ x => x,fun _ x => .inl x,by simp,by simp,rfl,rfl⟩
theorem Gains.trans {t u v : IpltTable} {a b} (x : Gains t u a) (y : Gains u v b) : Gains t v (a ++ b) where
  all k mem := by
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨s,at_⟩ := Option.ne_none_iff_exists'.1 (x.all k mem)
      rw [y.old k s at_]; simp
    · exact y.all k mem
  old k s at_ := y.old k s (x.old k s at_)
  extra k at_ := by
    rcases y.extra k at_ with at_ | mem
    · exact (x.extra k at_).imp id fun m => List.mem_append_left _ m
    · exact .inr (List.mem_append_right _ mem)
  size := by have := x.size; have := y.size; simp; omega
  entries := by have := x.entries; have := y.entries; simp; omega
  canonical := y.canonical.trans x.canonical
  resolver := y.resolver.trans x.resolver

/-- A new name in the table, with the next slot if it has none. -/
theorem enters {place t places} (h : Shared place t places) (k : GotTarget) (few : t.keys.val.length < 2^32-1) :
    ∃ u, IpltTable.try_add t k = ok (true,u) ∧ Stubs (Same place) u ∧ Gains t u [k] ∧ (∀ j, j ≠ k → look u.slots j = look t.slots j) ∧
      (∀ (i : Nat) j, t.keys.val[i]? = some j → u.keys.val[i]? = some j) := by
  obtain ⟨u,run,good,now,new,ca,re,grow⟩ := added Same.refl h.stubs k few
  refine ⟨u,run,good,⟨?_,?_,?_,?_,grow,ca,re⟩,fun j ne => by rw [now]; simp [ne],fun i j at_ => ?_⟩
  · intro j mem
    obtain rfl := List.mem_singleton.1 mem
    rw [now]
    by_cases x : look t.slots j = none <;> simp [x]
  · intro j s at_
    rw [now]
    by_cases x : j = k
    · subst x; simp [at_]
    · simp [x,at_]
  · intro j at_
    by_cases x : j = k
    · exact .inr (by simp [x])
    · rw [now] at at_; simp only [x,false_and,ite_false] at at_; exact .inl at_
  · rw [new]; split <;> simp
  · rw [new]
    split
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 at_).1]; exact at_
    · exact at_

omit [ForeignCalls σ]

/-- A name whose place has a slot gets that slot. -/
theorem takes {place : GotTarget → Option Place} {t : IpltTable} {places} (h : Shared place t places) (k : GotTarget) {p : Place} {s : IpltSlotId} (at_ : place k = some p) (there : look places p = some s) :
    ∃ more, std.collections.hash.map.HashMap.insert (S := rustc_hash.FxBuildHasher) (Clause2_Hasher := rustc_hash.FxHasher) bald_got_key.GotTarget.Insts.CoreCmpEq
        bald_got_key.GotTarget.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher t.slots k s = ok (look t.slots k,more) ∧
      Shared place {t with slots := more} places ∧ Gains t {t with slots := more} [k] := by
  obtain ⟨j,key,own⟩ := h.real p s there
  obtain ⟨more,insert,now,wide_⟩ := inserted bald_got_key.GotTarget.Insts.CoreCmpEq t.slots k s (target_eq k) (S := rustc_hash.FxBuildHasher) (H := rustc_hash.FxHasher)
    (b := bald_got_key.GotTarget.Insts.CoreHashHash) (c := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
  have stay : ∀ j r, look t.slots j = some r → look more j = some r := by
    intro j r x
    rw [now]
    split
    · rename_i e; subst e
      exact there.symm.trans (h.whole j r p x at_)
    · exact x
  refine ⟨more,insert,⟨⟨?_,?_⟩,?_,h.real⟩,⟨?_,stay,?_,by simp,wide_,rfl,rfl⟩⟩
  · intro i j x
    obtain ⟨r,y,z⟩ := h.stubs.own i j x
    exact ⟨r,stay _ _ y,z⟩
  · intro i r x
    simp only [now] at x
    split at x
    · rename_i e; subst e
      obtain rfl := Option.some.inj x
      exact ⟨j,key,.inr ⟨p,at_,own⟩⟩
    · exact h.stubs.right i r x
  · intro i r q x y
    simp only [now] at x
    split at x
    · rename_i e; subst e
      obtain rfl := Option.some.inj x
      rw [at_] at y
      obtain rfl := Option.some.inj y
      exact there
    · exact h.whole i r q x y
  · intro i mem
    obtain rfl := List.mem_singleton.1 mem
    simp [now]
  · intro i x
    simp only [now] at x
    split at x
    · rename_i e; exact .inr (by simp [e])
    · exact .inl x

/-- One round of the loop, with the fields of the resolution that it takes apart. -/
private abbrev body (r : bald_resolve_types.Resolution) (files : Slice bald_input_types.ObjectFile) (targets : Slice GotTarget) (lld : Bool)
    (x : core.slice.iter.Iter GotTarget × IpltTable × std.collections.hash.map.HashMap Place IpltSlotId) :=
  add_targets_loop.body r targets lld files r.lld_symbol_ranks r.lazy_definitions r.lazy_default_versions
    r.globals r.values r.file_globals r.shards.maps r.shards.keyed
    r.start_stop_defined r.start_stop_renamed r.linker_aliases r.defsym_aliases
    r.has_common r.mixed_tls r.undefined r.undefined_tail r.positional_history
    r.strong_dynamic_references r.absolute_assigned r.fixed_assigned
    r.moving_absolute_assigned r.script_symbols
    r.dso_name_globals r.rejected_symbols r.active_script_provides
    r.script_locals r.inherited_version_nodes r.original_script_defs
    r.discarded_dynamic_sizes r.excluded_visibility r.gc_parents
    r.gc_dead_globals r.undefined_assigned r.script_sections
    r.cross_ref_sections r.debug_unwraps x.1 x.2.1 x.2.2

private theorem joins (r : bald_resolve_types.Resolution) (files : Slice bald_input_types.ObjectFile) (targets : Slice GotTarget) (lld : Bool) (place : GotTarget → Option Place)
    {t : IpltTable} {places} (h : Shared place t places) (k : GotTarget) (few : t.keys.val.length < 2^32-1)
    (knows : (if lld then ok none else resolver_place files r k) = ok (place k))
    {it after : core.slice.iter.Iter GotTarget} (next : core.slice.iter.IteratorSliceIter.next it = ok (some k,after)) :
    ∃ u places', body r files targets lld (it,t,places) = ok (.cont (after,u,places')) ∧ Shared place u places' ∧ Gains t u [k] := by
  unfold body add_targets_loop.body
  simp only [next,bind_ok,uncurry]
  erw [knows]
  simp only [bind_ok]
  obtain ⟨u,run,good,gains,others,keep⟩ := enters h k few
  cases at_ : place k with
  | none =>
    refine ⟨u,places,by simp only [run,bind_ok,ite_true,uncurry],⟨good,?_,?_⟩,gains⟩
    · intro j s p x y
      have : j ≠ k := by rintro rfl; rw [at_] at y; cases y
      exact h.whole j s p (others j this ▸ x) y
    · intro p s x
      obtain ⟨j,y,z⟩ := h.real p s x
      exact ⟨j,keep _ _ y,z⟩
  | some p =>
    have look_ : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket Place) (TupleVUT.Insts.CoreCmpEq bald_input_types.FileId.Insts.CoreCmpEq
        (core.option.Option.Insts.CoreCmpEq bald_input_types.SectionId.Insts.CoreCmpEq) core.cmp.EqU64) places p = ok (look places p) :=
      std.collections.hash.map.HashMap.get.spec _ _ places p id (fun _ _ => rfl) (place_eq p)
    simp only [std.collections.hash.map.HashMap.is_empty,std.collections.hash.map.HashMap.reserve,bind_ok,ite_self]
    simp only [look_,bind_ok]
    cases there : look places p with
    | none =>
      have vacant : look t.slots k = none := by
        by_contra x
        obtain ⟨s,x⟩ := Option.ne_none_iff_exists'.1 x
        rw [h.whole k s p x at_] at there; cases there
      obtain ⟨s,new⟩ := Option.ne_none_iff_exists'.1 (gains.all k (by simp))
      obtain ⟨more,insert,now,_⟩ := inserted (TupleVUT.Insts.CoreCmpEq bald_input_types.FileId.Insts.CoreCmpEq (core.option.Option.Insts.CoreCmpEq bald_input_types.SectionId.Insts.CoreCmpEq)
        core.cmp.EqU64) places p s (place_eq p) (S := rustc_hash.FxBuildHasher) (H := rustc_hash.FxHasher)
        (b := TupleTBC.Insts.CoreHashHash bald_input_types.FileId.Insts.CoreHashHash (core.option.Option.Insts.CoreHashHash bald_input_types.SectionId.Insts.CoreHashHash) U64.Insts.CoreHashHash)
        (c := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
      refine ⟨u,more,?_,⟨good,?_,?_⟩,gains⟩
      · simp only [run,bind_ok,ite_true,std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index,searched,new,insert,uncurry]
      · intro j r q x y
        rw [now]
        by_cases e : j = k
        · subst e
          obtain rfl : p = q := by rw [at_] at y; exact Option.some.inj y
          rw [new] at x
          simpa using x
        · have old := h.whole j r q (others j e ▸ x) y
          have : q ≠ p := by rintro rfl; rw [there] at old; cases old
          simp [this,old]
      · intro q r x
        rw [now] at x
        split at x
        · rename_i e
          obtain rfl := Option.some.inj x
          subst e
          obtain ⟨j,y,z⟩ := good.right k s new
          refine ⟨j,y,?_⟩
          rcases z with rfl | ⟨q,z,w⟩
          · exact at_
          · rw [w,← z,at_]
        · obtain ⟨j,y,z⟩ := h.real q r x
          exact ⟨j,keep _ _ y,z⟩
    | some s =>
      obtain ⟨more,insert,own,gains⟩ := takes h k at_ there
      exact ⟨{t with slots := more},places,by simp only [insert,bind_ok,uncurry],own,gains⟩

/-- `add_targets` gives each IFUNC that a file uses a slot. Names with one resolver share it, and the slots of the files before stay. -/
theorem shared (r : bald_resolve_types.Resolution) (files : Slice bald_input_types.ObjectFile) (targets : Slice GotTarget) (lld : Bool) (place : GotTarget → Option Place)
    {t : IpltTable} {places} (h : Shared place t places) (few : t.keys.val.length + targets.val.length < 2^32)
    (knows : ∀ k ∈ targets.val, (if lld then ok none else resolver_place files r k) = ok (place k)) :
    ∃ u places', add_targets t places (files,r) targets lld = ok (true,u,places') ∧ Shared place u places' ∧ Gains t u targets.val := by
  let I : Nat → _ → Prop := fun n (x : core.slice.iter.Iter GotTarget × IpltTable × std.collections.hash.map.HashMap Place IpltSlotId) =>
    x.1 = ⟨targets,n⟩ ∧ Shared place x.2.1 x.2.2 ∧ Gains t x.2.1 (targets.val.take n)
  obtain ⟨⟨b,u,places'⟩,run,rfl,own,gains⟩ := LoopRun.run (body r files targets lld) targets.val.length I (fun x => x.1 = true ∧ Shared place x.2.1 x.2.2 ∧ Gains t x.2.1 targets.val) (by
      rintro n ⟨_,u,places'⟩ ⟨rfl,own,gains⟩
      cases d : targets.val.drop n with
      | nil =>
        refine .inr ⟨(true,u,places'),?_,rfl,own,?_⟩
        · simp only [body,add_targets_loop.body,LoopRounds.noItem targets n d,bind_ok,uncurry]
        · rwa [List.take_of_length_le (List.drop_eq_nil_iff.1 d)] at gains
      | cons k ks =>
        obtain ⟨next,_,mem⟩ := LoopRounds.item targets n k ks d
        have inside : n < targets.val.length := by
          by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at d; cases d
        have small := gains.size
        rw [List.length_take] at small
        obtain ⟨v,places'',run,own',more⟩ := joins r files targets lld place own k (by simp only at small ⊢; omega) (knows k mem) next
        refine .inl ⟨_,run,inside,rfl,own',?_⟩
        have : targets.val.take (n+1) = targets.val.take n ++ [k] := by
          rw [List.take_add_one]
          rw [List.drop_eq_getElem_cons inside,List.cons.injEq] at d
          simp [List.getElem?_eq_getElem inside,d.1]
        rw [this]
        exact gains.trans more)
    0 (⟨targets,0⟩,t,places) ⟨rfl,h,Gains.nothing t⟩
  refine ⟨u,places',?_,own,gains⟩
  unfold add_targets
  simp only [alloc.vec.Vec.is_empty,std.collections.hash.map.HashMap.reserve,alloc.vec.Vec.reserve,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,uncurry,
    bind_ok,ite_self]
  unfold add_targets_loop
  exact run

#print axioms shared
end IfuncSlots
