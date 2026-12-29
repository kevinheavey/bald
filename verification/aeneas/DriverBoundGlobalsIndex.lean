import DriverUndefinedCopy

/-! The saved cursor separates two kinds of growth. Only globals added
after the GNU bounds are appended to the gathered diagnostic indices. -/
open Aeneas Aeneas.Std Result bald_resolve_assign DriverUndefinedCopy
open bald_undefined_diagnose.DriverProductionEligibility
open bald_resolve_shard_state (Placed ShardLists ShardOut candidates_exact)
open LinkReference.Equivalence.DriverFinishFields (decode)
namespace DriverBoundGlobals
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {α δ β O : Type} [Foreign α] [bald_undefined_diagnose.Foreign δ]
  [bald_resolve_shard_state.Foreign β]

/-- On the extension of the merged table the missing indices are exactly
the new bounds. Old indices may be stale, so this is deliberately not an
equivalence between membership and rank zero. -/
structure Extended (merged first : Nat) (lists : ShardLists) (final : List (Assigned α))
    (res : bald_undefined_diagnose.bald_resolve_types.Resolution (σ := δ)) : Prop where
  before : merged ≤ first
  afterReset : first ≤ final.length
  assembly : Assembly first lists final res
  tail : res.undefined_tail.val = res.globals.val.length
  unique : (ids res.undefined).Nodup
  valid : ∀ i ∈ ids res.undefined, i < res.globals.val.length
  added : ∀ i, merged ≤ i → (i ∈ ids res.undefined ↔ first ≤ i ∧ i < final.length)
  gap : ∀ i, merged ≤ i → i < first → ∃ g, res.globals.val[i]? = some g ∧
    g.def = .LinkerDefined ∧ g.rank = 3#u8

variable [Calls α]
  {look : bald_resolve_names.NameIndex (σ := α) → List Nat → Option Nat}
  {spell : bald_global_name.ShortBytes (σ := α) → List Nat}
  {keys : bald_input_name.NameHashKeys (σ := α)}
  {f : CallsOn α O} {plan : order.Plan} {may must : List Nat → Prop}

theorem extended (bytes : Bytes α δ)
    (shell : bald_undefined_diagnose.bald_resolve_types.Resolution (σ := δ))
    (core : O) {tables : List (ShardTable β)} {out : Slice (ShardOut (σ := β))}
    {lists : ShardLists} (placed : Placed 0 tables out.val)
    (gather : ShardLists.gather out = ok lists)
    {arena sh values r} {gs : alloc.vec.Vec (Assigned α)}
    (size : (tables.flatMap (·.val)).length = gs.val.length)
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (finds : Finds look spell keys) (initial : Tabled look spell sh gs.val)
    (idle : Idle (hooks f)) (binds : Binds (hooks f) spell may must)
    (ran : order.settle (hooks f) arena sh gs values keys plan
      ⟨core,gs.val.length,lists.undefined⟩ = ok r) :
    let t := r.2.2.2.2
    let final := r.2.2.1
    let res := publish bytes shell final t.undefined
    (decode Control_bald_resolve_run.data_fn_finish).bind (read bytes shell final t.undefined) =
      some res ∧ Extended gs.val.length t.first lists final.val res := by
  have slice : SliceBind f := fun h => (binds h).2.1
  obtain ⟨before,grown,_,_,origin⟩ := settle finds idle slice few initial ran
  obtain ⟨_,_,returned_,assembly,_,_,tail,unique,valid,_,members,_⟩ :=
    assembled bytes shell core placed gather size few finds initial idle slice ran
  refine ⟨returned_,before,grown,assembly,tail,unique,valid,?_,?_⟩
  · intro i lower
    rw [members]
    apply or_iff_right_of_imp
    intro old
    have gathered : ids lists.undefined = bald_resolve_shard_state.candidates 0
        (tables.flatMap (·.val)) := (candidates_exact placed (lt_of_eq_of_lt size (by omega)) gather).1
    rw [gathered] at old
    obtain ⟨⟨g,k⟩,mem,rfl⟩ := List.mem_map.mp old
    have lt := (List.getElem?_eq_some_iff.mp
      (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp mem).1)).1
    exact False.elim ((Nat.not_lt_of_ge lower) (lt_of_lt_of_eq lt size))
  · intro i lower upper
    obtain ⟨n,pos,h⟩ := origin binds i upper
    have bound : plan.bounds = true ∧ Three n := by
      apply h.resolve_right
      intro old
      obtain ⟨a,slot,_⟩ := (initial n i).mp old
      exact (Nat.not_lt_of_ge lower) (List.getElem?_eq_some_iff.mp slot).1
    have done := (settled finds idle binds few initial ran).1
    obtain ⟨a,slot,linker,rank⟩ := done.own bound.1 n bound.2
    rw [At,pos] at slot
    change r.2.2.1.val[i]? = some a at slot
    refine ⟨row bytes a,?_,?_,rank⟩
    · simp only [publish,alloc.vec.Vec.from_val,List.getElem?_map,slot,Option.map_some]
    · change tag a.def = _
      rw [linker]
      rfl

#print axioms extended
end DriverBoundGlobals
