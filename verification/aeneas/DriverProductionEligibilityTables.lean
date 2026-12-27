import ShardLists
import UndefinedCandidates
import OrderedNames

/-! From the explicit shard lists to the two checks on the Resolution
passed to diagnose_live_undefined. No assumptions on the tail cursor. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverProductionEligibility
open bald_resolve_types (Global Resolution)
open bald_undefined_collect.candidates (needs_definition)
open bald_resolve_shard_state (ShardLists ShardOut Placed candidates_exact)

variable {σ : Type} [Foreign σ]

/-- Definitionally the row test in DriverPositiveDiag.ready. -/
def clear (g : Global (σ := σ)) : Bool :=
  g.rank != 0#u8 || (match g.def with | .WeakUndef => g.strong == 0#u32 | _ => true)

def ready (res : Resolution (σ := σ)) : Bool :=
  res.globals.val.all clear &&
    res.undefined.val.all fun id => decide ((show Std.U32 from id).val < res.globals.val.length)

theorem clear_iff (g : Global (σ := σ)) :
    clear g = true ↔ (g.rank = 0#u8 → g.def = .WeakUndef → g.strong = 0#u32) := by
  unfold clear
  by_cases rank : g.rank = 0#u8 <;> cases g.def <;> simp [rank]

/-- Check the actual GNU predicate even on rows the two walks may skip. -/
theorem skipped [Calls σ] {res : Resolution (σ := σ)} (tables : ready res = true)
    {g} (mem : g ∈ res.globals.val) (relocatable : Bool) :
    needs_definition g ⟨relocatable,false,false,false⟩ = ok false := by
  have quiet := (clear_iff g).mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp tables).1 g mem)
  by_cases rank : g.rank = 0#u8
  · simp only [needs_definition,bald_resolve_types.RANK_UNDEF,rank,bne_self_eq_false,
      Bool.false_eq_true,ite_false]
    cases h : g.def <;> simp only [bind_ok,ite_true,Bool.false_eq_true,ite_false]
    · have no : Global.strong_ref g = ok none := by
        unfold Global.strong_ref
        rw [quiet rank h]
        rfl
      simp [no,bald_resolve_types.LostCopy.Insts.CoreCmpPartialEqLostCopy.eq]
    · simp [bald_resolve_types.DynamicSource.Insts.CoreCmpPartialEqDynamicSource.eq]
      split <;> simp
  · simp [needs_definition,bald_resolve_types.RANK_UNDEF,rank]

variable {β : Type} [bald_resolve_shard_state.Foreign β]
  {α : Type} [bald_resolve_assign.Foreign α]

abbrev ShardTable (β : Type) [bald_resolve_shard_state.Foreign β] :=
  Slice (bald_resolve_shard_state.bald_resolve_types.Global (σ := β))

abbrev Assigned (α : Type) [bald_resolve_assign.Foreign α] :=
  bald_resolve_assign.bald_resolve_types.Global (σ := α)

/-- Cross-crate handoff for the static slice. The untranslated assembly
copies the final table in order. steps::Rest extends the gathered IDs by
the range of globals added since merge_mid. No later table growth here. -/
structure Assembly (first : Nat) (lists : ShardLists) (final : List (Assigned α))
    (res : Resolution (σ := σ)) : Prop where
  size : res.globals.val.length = final.length
  copy : ∀ (i : Nat) g, res.globals.val[i]? = some g → ∃ a, final[i]? = some a ∧
    g.rank = a.rank ∧ (g.def = .WeakUndef ↔ a.def = .WeakUndef)
  indices : (res.undefined.val.map fun id => (show Std.U32 from id).val) =
    (lists.undefined.val.map fun id => (show Std.U32 from id).val) ++
      List.range' first (final.length - first)

/-- A stale ID from before assignment remains in bounds, just like an ID
added by Rest. It need no longer designate a rank-zero global. -/
theorem valid {tables : List (ShardTable β)} {shards : Slice (ShardOut (σ := β))}
    {lists : ShardLists} (placed : Placed 0 tables shards.val)
    (few : (tables.flatMap (·.val)).length < 2^32)
    (gather : ShardLists.gather shards = ok lists)
    {final : List (Assigned α)} {res : Resolution (σ := σ)}
    (assembly : Assembly (tables.flatMap (·.val)).length lists final res)
    (grown : (tables.flatMap (·.val)).length ≤ final.length) :
    ∀ id ∈ res.undefined.val, (show Std.U32 from id).val < res.globals.val.length := by
  intro id mem
  have included : (show Std.U32 from id).val ∈
      res.undefined.val.map (fun x => (show Std.U32 from x).val) := List.mem_map.mpr ⟨id,mem,rfl⟩
  have collected : (lists.undefined.val.map fun x => (show Std.U32 from x).val) =
      bald_resolve_shard_state.candidates 0 (tables.flatMap (·.val)) :=
    (candidates_exact placed few gather).1
  rw [assembly.indices,collected] at included
  rw [assembly.size]
  rcases List.mem_append.mp included with old | added
  · obtain ⟨⟨g,i⟩,mem,eq⟩ := List.mem_map.mp old
    have lt := (List.getElem?_eq_some_iff.mp
      (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp mem).1)).1
    exact lt_of_eq_of_lt eq.symm (lt_of_lt_of_le lt grown)
  · have := List.mem_range'_1.mp added
    omega

#print axioms clear_iff
#print axioms skipped
#print axioms valid
end bald_undefined_diagnose.DriverProductionEligibility
