import WalkVisibleExample
import WalkKinds
import ShardTable

/-! What the walk of `WalkVisibleExample` says about its one name, and what Bald's own table says about one of four. -/
open Aeneas Aeneas.Std Result bald_resolve_walk SymbolStepCases WalkVisibleExample
namespace WalkShardExample

private theorem steady_ : Steady (fun _ _ _ => True) inputs on := fun _ _ _ _ _ _ _ _ _ _ => trivial

/-- **The strong definition of the third file wins**, and nothing that only the linker defines does. -/
theorem defined : ∃ out g, walk_shard SymbolStepCases.table reports inputs none (list []) nothing [] = ok out ∧ out.1 = some g ∧
    (∃ o ∈ symbolsOf inputs on (places on inputs.files.val.length) 0, o.live = true ∧ g.def = .Section o.source) ∧
    g.def ≠ .LinkerDefined ∧ g.def ≠ .WeakUndef ∧ ∃ p ∈ places on inputs.files.val.length, nameAt on p = 0 := by
  obtain ⟨out,g,run,some_,rank⟩ := runs
  have shown : shows out.1 0 = some g := some_
  obtain ⟨c,holds,kind⟩ := walk_kinds lawful steady_ (fun h => by cases h) (by decide) trivial (fun n => by simp [shows]) run shown
  obtain ⟨own,_,empty⟩ := walk_own holds kind
  obtain ⟨p,m,named,_⟩ := walk_named (called := fun _ n => n = ()) lawful steady_ (fun h => by cases h) (by decide)
    (fun _ _ _ _ _ _ _ => rfl) (t := none) trivial
    (fun n => by simp [shows]) run 0 g shown
  refine ⟨out,g,run,some_,?_,own,fun h => ?_,p,m,named⟩
  · have three : c.rank = 3 := by
      rcases holds.2 with ⟨h,_⟩ | ⟨h,_⟩
      · rw [← h,rank]; rfl
      · exact h
    have is := holds.1
    cases kind with
    | nothing => cases three
    | placed m live _ => exact ⟨_,m,live,is⟩
    | common => cases three
  · have := empty.mp h
    rw [rank] at this
    exact absurd (congrArg (·.val) this) (by decide)

private theorem nothing_yet : ∀ c ∈ cells.val, c = none := by simp [cells,list]
/-- The bits of a new table fit its cells. -/
theorem new_table : ∃ ready back, bald_resolve_shard_state.first_uses.FirstUses.new cells = ok (⟨cells,ready⟩,back) ∧ FirstWrites.Fits cells ready :=
  FirstWrites.new_fits cells nothing_yet

/-- **Bald's own table settles the third name** by the steps of its symbols. -/
theorem table_settled : ∃ out g ids, walk_shard (bald_resolve_walk.table table_ 0#usize 10#u32 false false) reports walked ⟨⟨list [],list [],0#usize⟩,cells,ready⟩
    (list []) nothing [] = ok out ∧ (out.1.cells.val[3]?).join = some g ∧ Heard reports [] ids out.2.2.2 ∧
    Settles walked (contents table_ 0#usize 10#u32 false false) (fun n => (out.1.cells.val[n]?).join)
      (places (contents table_ 0#usize 10#u32 false false) walked.files.val.length) ids 3 := by
  obtain ⟨out,g,run,some_,_⟩ := region_runs
  obtain ⟨ids,all,heard⟩ := region_exact table_ 0#usize 10#u32 false false (fun h => by cases h) (by decide) nothing_yet ready_fits run
  exact ⟨out,g,ids,run,some_,heard,all 3⟩

/-- A table with a value for its only name gives that value back. -/
theorem finished : ∃ s back, bald_resolve_shard_state.first_uses.FirstUses.finish
    (⟨list [some fresh],⟨.from [1#u64] (by simp; scalar_tac),1#usize⟩⟩ : bald_resolve_shard_state.first_uses.FirstUses (bald_resolve_types.Global (σ := Unit))) =
      ok (s,back) ∧ s.val = [fresh] :=
  FirstWrites.finish_exact ⟨by decide,fun i v at_ => by
    match i with
    | 0 => cases at_; decide +kernel
    | _+1 => simp [list,Slice.from_val] at at_,by decide⟩ [fresh] rfl

#print axioms defined
#print axioms new_table
#print axioms table_settled
#print axioms finished
end WalkShardExample
