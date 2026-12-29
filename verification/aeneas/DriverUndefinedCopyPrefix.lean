import DriverUndefinedCopy
import DriverDiagnosticRoom

/-! Rank-zero coverage of the saved diagnostic prefix. A synthetic GNU
bound is below the reset cursor but absent from the ID list. The final
define_all makes it rank three. Numeric assignments can leave stale
IDs in that list, which checkedPrefix deliberately allows. -/
open Aeneas Aeneas.Std Result bald_resolve_assign
open bald_undefined_diagnose.DriverProductionEligibility
open bald_undefined_diagnose.DriverDiagnosticRoom
open bald_resolve_shard_state (Placed ShardLists ShardOut candidates_exact)
open private at_join from OrderedNames
namespace DriverUndefinedCopy
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem complete {ranks xs : List Nat} (tail : Nat) (unique : xs.Nodup)
    (all : ∀ i, ranks[i]? = some 0 → i ∈ xs) : prefixCheck ranks xs tail = true := by
  let missing := fun i : Nat => decide (i < tail ∧ ranks[i]? = some 0)
  have hits : (xs.filter missing).Nodup := unique.filter _
  have full : ((List.range ranks.length).filter missing).Nodup := List.nodup_range.filter _
  refine decide_eq_true ⟨hits,Nat.le_antisymm (hits.length_le_of_subset ?_)
    (full.length_le_of_subset ?_)⟩
  · intro i h
    have found := (List.mem_filter.mp h).2
    have zero : i < tail ∧ ranks[i]? = some 0 := of_decide_eq_true found
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp zero.2).1,found⟩
  · intro i h
    have found := (List.mem_filter.mp h).2
    have zero : i < tail ∧ ranks[i]? = some 0 := of_decide_eq_true found
    exact List.mem_filter.mpr ⟨all i zero.2,found⟩

variable {σ δ β O : Type} [Foreign σ]
  {look : bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
  {spell : bald_global_name.ShortBytes (σ := σ) → List Nat}
  {may must : List Nat → Prop}

private theorem oldZero {sh sh' gs final bounds xs}
    (tabled : Tabled look spell sh gs)
    (done : Settled look spell may must bounds xs sh gs sh' final)
    {i g} (hit : final[i]? = some g) (zero : g.rank = 0#u8)
    (origin : ∃ n, look sh' n = some i ∧ (bounds = true ∧ Three n ∨ look sh n = some i)) :
    ∃ a, gs[i]? = some a ∧ a.rank = 0#u8 := by
  obtain ⟨n,pos,whereFrom⟩ := origin
  have here := at_join pos hit
  have rank : ∀ y, At look sh' final n = some y → y.rank = 0#u8 := by
    intro y h
    cases Option.some.inj (here.symm.trans h)
    exact zero
  have free : bounds = true → ¬ Three n := by
    intro b t
    obtain ⟨y,h,_,r⟩ := done.own b n t
    exact (by decide : (3#u8 : Std.U8) ≠ 0#u8) (r.symm.trans (rank y h))
  have absent : latest xs n = none := by
    cases eq : latest xs n with
    | none => rfl
    | some v =>
      obtain ⟨y,h,_,r⟩ := done.defsym n v free eq
      exact False.elim ((by decide : (3#u8 : Std.U8) ≠ 0#u8) (r.symm.trans (rank y h)))
  have old := whereFrom.resolve_left (fun h => free h.1 h.2)
  obtain ⟨a,row,_⟩ := (tabled n i).mp old
  refine ⟨a,row,?_⟩
  by_contra ne
  obtain ⟨y,h,_,r⟩ := done.object n a free absent (at_join old row) ne
  exact ne (r.symm.trans (rank y h))

variable [Calls σ] [bald_undefined_diagnose.Foreign δ] [bald_resolve_shard_state.Foreign β]
  {keys : bald_input_name.NameHashKeys (σ := σ)} {f : CallsOn σ O} {plan : order.Plan}

theorem coverage (bytes : Bytes σ δ)
    (shell : bald_undefined_diagnose.bald_resolve_types.Resolution (σ := δ))
    (core : O) {tables : List (ShardTable β)} {out : Slice (ShardOut (σ := β))}
    {lists : ShardLists} (placed : Placed 0 tables out.val)
    (gather : ShardLists.gather out = ok lists)
    {arena sh values r} {gs : alloc.vec.Vec (Assigned σ)}
    (ranks : (tables.flatMap (·.val)).map (·.rank) = gs.val.map (·.rank))
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (finds : Finds look spell keys) (tabled : Tabled look spell sh gs.val)
    (idle : Idle (hooks f)) (binds : Binds (hooks f) spell may must)
    (ran : order.settle (hooks f) arena sh gs values keys plan
      ⟨core,gs.val.length,lists.undefined⟩ = ok r) :
    checkedPrefix (publish bytes shell r.2.2.1 r.2.2.2.2.undefined) = true := by
  have size : (tables.flatMap (·.val)).length = gs.val.length := by
    simpa using congrArg List.length ranks
  have slice : SliceBind f := fun h => (binds h).2.1
  obtain ⟨_,_,_,_,_,_,_,unique,_,_,members,_⟩ :=
    assembled bytes shell core placed gather size few finds tabled idle slice ran
  have origin := (settle finds idle slice few tabled ran).2.2.2.2 binds
  have done := (settled finds idle binds few tabled ran).1
  have collected : ids lists.undefined = bald_resolve_shard_state.candidates 0
      (tables.flatMap (·.val)) := (candidates_exact placed (lt_of_eq_of_lt size (by omega)) gather).1
  unfold checkedPrefix
  apply complete _ unique
  intro i hit
  simp only [publish,alloc.vec.Vec.from_val,List.getElem?_map] at hit
  obtain ⟨g,slot,zero⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨a,pos,rfl⟩ := Option.map_eq_some_iff.mp slot
  apply (members i).mpr
  by_cases past : r.2.2.2.2.first ≤ i
  · exact .inr ⟨past,(List.getElem?_eq_some_iff.mp pos).1⟩
  left
  have z : a.rank = 0#u8 := UScalar.eq_of_val_eq zero
  obtain ⟨b,old,rank⟩ := oldZero tabled done pos z (origin i (by omega))
  have atRank : ((tables.flatMap (·.val)).map (·.rank))[i]? = some 0#u8 := by
    rw [ranks,List.getElem?_map,old,Option.map_some,rank]
  rw [List.getElem?_map] at atRank
  obtain ⟨x,atX,undef⟩ := Option.map_eq_some_iff.mp atRank
  rw [collected]
  exact List.mem_map.mpr ⟨(x,i),List.mem_filter.mpr
    ⟨List.mem_zipIdx_iff_getElem?.mpr atX,by simp [undef]⟩,rfl⟩

#print axioms coverage
end DriverUndefinedCopy
