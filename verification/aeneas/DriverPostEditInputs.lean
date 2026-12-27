import ArgsTypes
import ShardLists

/-! Value projections for the post-ICF caller. The caller must still identify its
fields with the selected parser mode and the gathered lists after resolution. -/
open bald_args_types
open Aeneas Aeneas.Std Result bald_args_elf bald_args_pe_gnu bald_resolve_shard_state
namespace DriverPostEdit

theorem gnu_projection : ParserDriver.lld_semantics .Gnu = ok false ∧
    ParserDriver.lld_semantics .Ld = ok true := ⟨rfl,rfl⟩

theorem final_projection (k : OutputKind) :
    k.is_relocatable = ok (match k with | .Relocatable => true | _ => false) := by
  cases k <;> rfl

theorem common_projection {σ : Type} [bald_resolve_shard_state.Foreign σ]
    {shards : Slice (ShardOut (σ := σ))} {lists : ShardLists}
    (ran : ShardLists.gather shards = ok lists)
    (clear : ∀ s ∈ shards.val, s.saw_common = false) :
    lists.has_common = false := by
  rw [(gathered ran).2.2.2]
  simp [List.any_eq_false]
  exact clear

#print axioms gnu_projection
#print axioms final_projection
#print axioms common_projection

end DriverPostEdit
