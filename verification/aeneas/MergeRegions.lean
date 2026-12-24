import MergeProbe

/-! Where the lengths and alignments of a name's regions come from. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- They are the ends and the largest alignments that `merge_shard` or `place_groups` leaves in each shard. -/
theorem name_regions_ends (count : Std.Usize) (shards : Slice ShardDedup) (n : Std.Usize) (all : count.val ≤ shards.val.length)
    (names : ∀ s ∈ shards.val, n.val < s.sizes.val.length ∧ n.val < s.aligns.val.length) :
    Ends (name_regions count shards n) fun r => ∀ sh < count.val, ∃ s sz al, shards.val[sh]? = some s ∧ s.sizes.val[n.val]? = some sz ∧
      s.aligns.val[n.val]? = some al ∧ r.val[sh]? = some (sz,al) := by
  unfold name_regions
  have spec := core.array.from_fn.spec count (name_regions.closure.Insts.CoreOpsFunctionFnMutTupleUsizePairU64U64 count) (shards,n)
    (fun _ g => g = (shards,n)) (fun sh p => ∃ s, shards.val[sh]? = some s ∧ s.sizes.val[n.val]? = some p.1 ∧ s.aligns.val[n.val]? = some p.2) rfl
    fun sh g lt same => ?_
  · obtain ⟨r,run,each⟩ := Straight.result spec
    refine ⟨r,run,fun sh lt => ?_⟩
    have inside : sh < r.val.length := by rw [r.property]; exact lt
    obtain ⟨s,one,two,three⟩ := each sh inside
    exact ⟨s,_,_,one,two,three,List.getElem?_eq_getElem inside⟩
  · subst same
    obtain ⟨s,got_⟩ := read_slice (v := shards) (i := sh) (by omega)
    have here := at_slice s got_
    obtain ⟨one,two⟩ := names s (List.mem_of_getElem? here)
    obtain ⟨sz,run1⟩ := got_returns one
    obtain ⟨al,run2⟩ := got_returns two
    have at1 := got sz run1
    have at2 := got al run2
    simp only [name_regions.closure.Insts.CoreOpsFunctionFnMutTupleUsizePairU64U64,name_regions.closure.Insts.CoreOpsFunctionFnMutTupleUsizePairU64U64.call_mut,
      uncurry,got_,run1,run2,bind_ok]
    exact (WP.spec_ok _).mpr ⟨⟨s,here,at1,at2⟩,rfl⟩

#print axioms name_regions_ends
end bald_layout_bin_merge_dedup
