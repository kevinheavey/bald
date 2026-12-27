import DriverDiagnosticRoom
import ShardLists

/-! Feed the gathered undefined IDs into the live diagnostic prefix check.
Rows can acquire definitions after gathering, and later globals can be
appended without changing the gathered IDs. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalWeak
open bald_undefined_diagnose.DriverDiagnosticRoom (checkedPrefix prefixCheck)
open bald_resolve_shard_state (ShardLists ShardOut Placed candidates_exact)

private theorem enough {ranks ids : List Nat} {tail : Nat} (distinct : ids.Nodup)
    (all : ∀ i : Nat, i < tail → ranks[i]? = some 0 → i ∈ ids) :
    prefixCheck ranks ids tail = true := by
  let missing := fun i : Nat => decide (i < tail ∧ ranks[i]? = some 0)
  let hits := ids.filter missing
  let want := (List.range ranks.length).filter missing
  have found : hits ⊆ want := by
    intro i mem
    have hit := (List.mem_filter.mp mem).2
    have zero : i < tail ∧ ranks[i]? = some 0 := of_decide_eq_true hit
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp zero.2).1,hit⟩
  have complete : want ⊆ hits := by
    intro i mem
    have hit := (List.mem_filter.mp mem).2
    have zero : i < tail ∧ ranks[i]? = some 0 := of_decide_eq_true hit
    exact List.mem_filter.mpr ⟨all i zero.1 zero.2,hit⟩
  have unique : hits.Nodup := distinct.filter missing
  have rangeUnique : want.Nodup := List.nodup_range.filter missing
  unfold prefixCheck
  exact decide_eq_true ⟨unique,Nat.le_antisymm (unique.length_le_of_subset found)
    (rangeUnique.length_le_of_subset complete)⟩

variable {β : Type} [bald_resolve_shard_state.Foreign β]
  {σ : Type} [bald_undefined_diagnose.Foreign σ]

private theorem withRange
    {tables : List (Slice (bald_resolve_shard_state.bald_resolve_types.Global (σ := β)))}
    {shards : Slice (ShardOut (σ := β))} {lists : ShardLists}
    (placed : Placed 0 tables shards.val) (few : (tables.flatMap (·.val)).length < 2^32)
    (gather : ShardLists.gather shards = ok lists)
    {res : bald_undefined_diagnose.bald_resolve_types.Resolution (σ := σ)}
    (extra : Nat)
    (indices : (res.undefined.val.map fun i => (show Std.U32 from i).val) =
      (lists.undefined.val.map fun i => (show Std.U32 from i).val) ++
        List.range' (tables.flatMap (·.val)).length extra)
    (tail : min res.undefined_tail.val res.globals.val.length ≤
      (tables.flatMap (·.val)).length + extra)
    (rank : ∀ (i : Nat) a g, (tables.flatMap (·.val))[i]? = some a →
      res.globals.val[i]? = some g → g.rank = 0#u8 → a.rank = 0#u8) :
    checkedPrefix res = true := by
  obtain ⟨collected,distinct⟩ := candidates_exact placed few gather
  change (lists.undefined.val.map fun i => (show Std.U32 from i).val) = _ at collected
  unfold checkedPrefix
  rw [indices]
  apply enough
  · refine List.nodup_append.mpr ⟨distinct,List.nodup_range' 1,?_⟩
    intro i mem j added
    rw [collected] at mem
    obtain ⟨⟨g,k⟩,found,eq⟩ := List.mem_map.mp mem
    have lt := (List.getElem?_eq_some_iff.mp
      (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp found).1)).1
    exact ne_of_lt (lt_of_eq_of_lt eq.symm (lt_of_lt_of_le lt (List.mem_range'_1.mp added).1))
  intro i before zero
  rw [List.getElem?_map] at zero
  obtain ⟨g,get,eq⟩ := Option.map_eq_some_iff.mp zero
  apply List.mem_append.mpr
  by_cases early : i < (tables.flatMap (·.val)).length
  · left
    have old := List.getElem?_eq_getElem early
    have undef := rank i _ g old get (UScalar.eq_of_val_eq eq)
    rw [collected]
    exact List.mem_map.mpr ⟨(_,i),List.mem_filter.mpr
      ⟨List.mem_zipIdx_iff_getElem?.mpr old,decide_eq_true undef⟩,rfl⟩
  · have inside := (List.getElem?_eq_some_iff.mp get).1
    exact .inr (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt early,by omega⟩)

/-- Only rank-zero rows at diagnosis must have had rank zero in the shards.
Stale gathered IDs are harmless. No condition on the appended rows. -/
theorem gatheredPrefix
    {tables : List (Slice (bald_resolve_shard_state.bald_resolve_types.Global (σ := β)))}
    {shards : Slice (ShardOut (σ := β))} {lists : ShardLists}
    (placed : Placed 0 tables shards.val) (few : (tables.flatMap (·.val)).length < 2^32)
    (gather : ShardLists.gather shards = ok lists)
    {res : bald_undefined_diagnose.bald_resolve_types.Resolution (σ := σ)}
    (indices : (res.undefined.val.map fun i => (show Std.U32 from i).val) =
      (lists.undefined.val.map fun i => (show Std.U32 from i).val))
    (tail : res.undefined_tail.val ≤ (tables.flatMap (·.val)).length)
    (rank : ∀ (i : Nat) a g, (tables.flatMap (·.val))[i]? = some a →
      res.globals.val[i]? = some g → g.rank = 0#u8 → a.rank = 0#u8) :
    checkedPrefix res = true := by
  apply withRange placed few gather 0 _ _ rank
  · simpa using indices
  · omega

/-- Rest includes every index added after gathering. The resulting list
covers all still-undefined rows regardless of the diagnostic tail. -/
theorem restPrefix
    {tables : List (Slice (bald_resolve_shard_state.bald_resolve_types.Global (σ := β)))}
    {shards : Slice (ShardOut (σ := β))} {lists : ShardLists}
    (placed : Placed 0 tables shards.val) (few : (tables.flatMap (·.val)).length < 2^32)
    (gather : ShardLists.gather shards = ok lists)
    {res : bald_undefined_diagnose.bald_resolve_types.Resolution (σ := σ)}
    (indices : (res.undefined.val.map fun i => (show Std.U32 from i).val) =
      (lists.undefined.val.map fun i => (show Std.U32 from i).val) ++
        List.range' (tables.flatMap (·.val)).length
          (res.globals.val.length - (tables.flatMap (·.val)).length))
    (rank : ∀ (i : Nat) a g, (tables.flatMap (·.val))[i]? = some a →
      res.globals.val[i]? = some g → g.rank = 0#u8 → a.rank = 0#u8) :
    checkedPrefix res = true := by
  exact withRange placed few gather _ indices (by omega) rank

/-- The new suffix is scanned separately. Moving its zero into the
prefix without listing it, or duplicating an active ID, fails the check. -/
theorem prefixControls :
    prefixCheck [0,3,0] [0,1] 2 = true ∧
    prefixCheck [0,3,0] ([0,1] ++ List.range' 2 1) 3 = true ∧
    prefixCheck [0,3,0] [0,1] 3 = false ∧
    prefixCheck [0,3,0] [0,0] 2 = false := by decide

#print axioms gatheredPrefix
#print axioms restPrefix
#print axioms prefixControls
end LinkReference.Equivalence.DriverRefusalWeak
