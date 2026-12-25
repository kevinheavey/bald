import MergeShelf

/-! A shard of the grouped route keeps one size and one alignment for each name, and an alignment there is that of an input, or 1. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table bald_layout_bin_merge_grouped
variable {σ : Type} [Foreign σ]

/-- The sizes and the alignments of `names` names. -/
structure Steady (names : Nat) (own : List Std.U64) (sizes aligns : List Std.U64) : Prop where
  sizes_ : sizes.length = names
  aligns_ : aligns.length = names
  known : ∀ a ∈ aligns, a = 1#u64 ∨ a ∈ own

theorem place_run_steady {R S : Type} (rows : bald_layout_bin_merge_grouped.Rows R) (sinks : bald_layout_bin_merge_grouped.Sink S) (run : Slice Rec) (sh : Std.Usize)
    (starts : Slice Std.Usize) (inputs : Inputs) (tables : Slice Table) (sizes aligns : Slice Std.U64) (current : Current) (frags : R) (sink : S) {names : Nat} {own : List Std.U64}
    (subset : ∀ a ∈ inputs.align.val, a ∈ own) (h : Steady names own sizes.val aligns.val) :
    Gives (place_run rows sinks run sh starts inputs tables sizes aligns current frags sink) fun x => Steady names own x.2.2.1.val x.2.2.2.1.val := by
  unfold place_run
  refine Gives.step fun _ _ => Gives.step fun _ _ => ?_
  unfold place_run_loop
  refine Gives.loops (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Rec) × Slice Table × Slice Std.U64 × Slice Std.U64 × Current × S =>
    Steady names own x.2.2.1.val x.2.2.2.1.val) ?_ h
  rintro ⟨it,tables,sizes1,aligns1,current,sink⟩ h
  dsimp only at h
  dsimp only [uncurry]
  unfold place_run_loop.body
  refine Gives.step fun x _ => ?_
  obtain ⟨p,it1⟩ := x
  cases p with
  | none => exact Gives.ret h
  | some p =>
    obtain ⟨index,r⟩ := p
    simp only [lift,bind_ok]
    maybe_add
    refine Gives.step fun _ _ => Gives.step fun it2 _ => Gives.step fun x entered => ?_
    obtain ⟨aligns2,input1,name1,align1,sink1⟩ := x
    have kept : aligns2.val.length = names ∧ ∀ a ∈ aligns2.val, a = 1#u64 ∨ a ∈ own := by
      split at entered
      · obtain ⟨_,_,entered⟩ := bound entered
        obtain ⟨a1,two,entered⟩ := bound entered
        obtain ⟨i5,three,entered⟩ := bound entered
        obtain ⟨s3,four,entered⟩ := bound entered
        obtain ⟨_,_,entered⟩ := bound entered
        simp only [ok.injEq,Prod.mk.injEq] at entered
        obtain ⟨rfl,-⟩ := entered
        have two := List.mem_of_getElem? (at_slice a1 two)
        have three := List.mem_of_getElem? (at_slice i5 three)
        obtain ⟨_,four⟩ := set_slice s3 four
        rw [four]
        refine ⟨by rw [List.length_set]; exact h.aligns_,fun a ma => ?_⟩
        rcases List.mem_or_eq_of_mem_set ma with ma | rfl
        · exact h.known a ma
        · unfold core.cmp.impls.OrdU64.max
          split
          · exact h.known i5 three
          · exact .inr (subset _ two)
      · simp only [ok.injEq,Prod.mk.injEq] at entered
        obtain ⟨rfl,-⟩ := entered
        exact ⟨h.aligns_,h.known⟩
    refine Gives.step fun x _ => Gives.step fun y cell => ?_
    obtain ⟨_,back⟩ := x
    obtain ⟨top,back'⟩ := y
    have back_ := (slice_mut _ cell).2
    refine Gives.step fun x _ => ?_
    obtain ⟨⟨_,_⟩,_,top1,_⟩ := x
    refine Gives.step fun _ _ => ?_
    first
      | exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret ⟨by dsimp only at back_ ⊢; rw [back_,List.length_set]; exact h.sizes_,kept.1,kept.2⟩
      | exact Gives.step fun _ _ => Gives.ret ⟨by dsimp only at back_ ⊢; rw [back_,List.length_set]; exact h.sizes_,kept.1,kept.2⟩

theorem place_groups_steady {R S : Type} (rows : bald_layout_bin_merge_grouped.Rows R) (sinks : bald_layout_bin_merge_grouped.Sink S) (groups : Slice Group) (sh : Std.Usize)
    (starts : Slice Std.Usize) (inputs : Inputs) (tables : Slice Table) (sizes aligns : Slice Std.U64) (frags : R) (sink : S) {names : Nat} {own : List Std.U64}
    (subset : ∀ a ∈ inputs.align.val, a ∈ own) (h : Steady names own sizes.val aligns.val) :
    Gives (place_groups rows sinks groups sh starts inputs tables sizes aligns frags sink) fun x => Steady names own x.2.1.val x.2.2.1.val := by
  unfold place_groups
  refine Gives.step fun _ _ => ?_
  unfold place_groups_loop
  refine Gives.loops (fun x : core.slice.iter.Iter Group × Slice Table × Slice Std.U64 × Slice Std.U64 × S × Current => Steady names own x.2.2.1.val x.2.2.2.1.val) ?_ h
  rintro ⟨it,tables,sizes1,aligns1,sink,current⟩ h
  dsimp only at h
  dsimp only [uncurry]
  unfold place_groups_loop.body
  refine Gives.step fun x _ => ?_
  obtain ⟨o,it1⟩ := x
  cases o with
  | none => exact Gives.ret h
  | some group =>
    refine Gives.step fun run _ => Gives.step fun x placed => ?_
    have := place_run_steady rows sinks run sh starts _ tables sizes1 aligns1 current frags sink subset h x placed
    obtain ⟨current1,tables1,sizes2,aligns2,sink1⟩ := x
    exact Gives.ret this

theorem place_steady (shard : Shard) (sh : Std.Usize) (grouped : Grouped) (inputs : Inputs) (frags) {names : Nat} {own : List Std.U64}
    (subset : ∀ a ∈ inputs.align.val, a ∈ own) (h : Steady names own shard.out.sizes.val shard.out.aligns.val) :
    Gives (Shard.place shard sh grouped inputs frags) fun s => Steady names own s.out.sizes.val s.out.aligns.val := by
  unfold Shard.place
  simp only [lift,bind_ok,uncurry,alloc.vec.Vec.deref_mut]
  refine Gives.step fun x ran => ?_
  have := place_groups_steady _ _ _ _ _ _ _ _ _ _ _ subset h x ran
  obtain ⟨tables,sizes,aligns,sink⟩ := x
  exact Gives.ret this

#print axioms place_steady
end bald_layout_bin_merge_dedup
