import MergeCosts
import MergeTables
import MergeLimits

/-! The grouped route from its inputs to its tables: `dedup_in_batches` scans and places one batch after the other,
and `Stocked` holds for its shards at the end. That threads share the table of a batch is in the model of `place_shards`, in which `par` says what the table holds in the end. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_merge_types bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table bald_layout_bin_merge_grouped
variable {σ : Type} [Foreign σ]

private theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
private theorem slice_val {T : Type} (v : alloc.vec.Vec T) : v.slice.val = v.val := rfl
private theorem made_val {T : Type} (s : Slice T) : (⟨s⟩ : alloc.vec.Vec T).val = s.val := rfl

/-- What the writer of `place_shards` says: a row that was written is in the table after the join. -/
def writerOf (final : List MergeFrag) : bald_parallel_write.SharedMut MergeFrag := fun slot row => (final[slot.val]?).any (place_shards.same row)

theorem same_row {a b : MergeFrag} (h : place_shards.same a b = true) : a = b := by
  obtain ⟨a1,a2,a3,a4,a5⟩ := a
  obtain ⟨b1,b2,b3,b4,b5⟩ := b
  simp only [place_shards.same,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,rfl⟩,h5⟩ := h
  rw [UScalar.eq_of_val_eq h1,UScalar.eq_of_val_eq h2,UScalar.eq_of_val_eq h3,UScalar.eq_of_val_eq h5]

theorem writer_stores (final : List MergeFrag) :
    Stores bald_parallel_write.SharedMut0MergeFrag.Insts.Bald_layout_bin_merge_groupedRows (writerOf final) final := by
  intro slot row u ran
  have ran : (if writerOf final slot row then ok () else fail .undef) = ok u := ran
  split at ran
  · rename_i yes
    unfold writerOf at yes
    cases at_ : final[slot.val]? with
    | none => rw [at_] at yes; cases yes
    | some x => rw [at_] at yes; rw [same_row yes]
  · simp at ran

/-- One shard's part of a batch. -/
theorem place_sound (shard : Shard) (sh : Std.Usize) (small_ : sh.val < 32) (grouped : Grouped) (inputs : Inputs) (final : List MergeFrag)
    (records : List (List Rec)) (sorted : List.Forall₂ Sorted records grouped.groups.val) (good : ∀ r ∈ records.flatten, Placeable inputs grouped.frag_start.val r)
    (old_ : Nat → List (Owned Hashes)) (held : Held old_ shard.tables.val shard.out.sizes.val shard.out.aligns.val) (B : Nat) (bounded : B < 2^63)
    (spent : ∀ sz ∈ shard.out.sizes.val, sz.val + ((shardRecs sh.val records.flatten).map (cost inputs)).sum ≤ B) :
    Gives (Shard.place shard sh grouped inputs (writerOf final)) fun s =>
      (∃ current, Shelf inputs grouped.frag_start.val final sh.val B (fun r => r ∈ records.flatten ∧ shardOfRec r = sh.val) 0
        old_ s.tables.val s.out.sizes.val s.out.aligns.val current) ∧ Grown shard.out.sizes.val s.out.sizes.val ∧ Grown shard.out.aligns.val s.out.aligns.val := by
  obtain ⟨runs,parts,le⟩ := runs_of inputs sh small_ sorted
  unfold Shard.place
  simp only [lift,bind_ok,uncurry,alloc.vec.Vec.deref_mut]
  refine Gives.step fun x ran => ?_
  have h := place_groups_sound _ _ (alloc.vec.Vec.deref grouped.groups) records (by rw [deref_val]; exact sorted) sh small_ (alloc.vec.Vec.deref grouped.frag_start) inputs (writerOf final) final
    (writer_stores final) (by rw [deref_val]; exact good) shard.tables.slice shard.out.sizes.slice shard.out.aligns.slice _ old_ held B bounded runs (by rw [deref_val]; exact parts) (fun sz m => by have := spent sz m; omega) x ran
  rw [deref_val] at h
  simp only [slice_val] at h
  refine Gives.ret ?_
  simp only [made_val]
  exact h

/-- The shards, one after another -/
theorem shards_placed (grouped : Grouped) (inputs : Inputs) (final) : ∀ (shards : List Shard) (k : Nat), Gives (place_shards.go grouped inputs final k shards) fun r => r.length = shards.length ∧
    ∀ (j : Nat) (shard : Shard) (sh : Std.Usize), shards[j]? = some shard → sh.val = k + j → ∃ after, r[j]? = some after ∧ Shard.place shard sh grouped inputs final = ok after
  | [], k => Gives.ret ⟨rfl,fun _ _ _ no => by simp at no⟩
  | shard :: rest, k => by
    refine Gives.step fun sh index_ => Gives.step fun after placed => Gives.step fun more others => Gives.ret ?_
    obtain ⟨size,all⟩ := shards_placed grouped inputs final rest (k+1) more others
    have is : sh.val = k := by
      unfold bald_par.index at index_
      split at index_
      · rw [← result_same index_]; simp
      · simp at index_
    refine ⟨by simp [size],fun j s u at_ eq => ?_⟩
    match j, at_ with
    | 0, at_ =>
      cases at_
      obtain rfl : sh = u := UScalar.eq_of_val_eq (by omega)
      exact ⟨after,rfl,placed⟩
    | j+1, at_ => exact all j s u at_ (by omega)

theorem place_shards_sound (par : bald_par.Par) (shards : Slice Shard) (grouped : Grouped) (inputs : Inputs) (frags : Slice MergeFrag) :
    Gives (place_shards par shards grouped inputs frags) fun r => r.1.val.length = shards.val.length ∧ r.2.val.length = frags.val.length ∧
      ∀ (sh : Std.Usize) (shard : Shard), shards.val[sh.val]? = some shard → ∃ after, r.1.val[sh.val]? = some after ∧ Shard.place shard sh grouped inputs (writerOf r.2.val) = ok after := by
  unfold place_shards
  refine Gives.step fun after placed => ?_
  obtain ⟨size,all⟩ := shards_placed grouped inputs _ shards.val 0 after placed
  split
  · rename_i fits
    have made {α : Type} (l : List α) (h) : (Slice.from l h).val = l := by simp
    refine Gives.ret ⟨by rw [made]; exact size,by rw [made,List.length_map,List.length_range],fun sh shard at_ => ?_⟩
    obtain ⟨after,h1,h2⟩ := all sh.val shard sh at_ (by omega)
    exact ⟨after,by rw [made]; exact h1,h2⟩
  · exact fun _ no => by simp at no

/-- A batch: every shard places its fragments, and each section gets its table. -/
theorem place_all_sound (par : bald_par.Par) (storage : bald_input_storage.LinkStorage) (shards : Slice Shard) (grouped : Grouped) (inputs : Inputs)
    (tables : alloc.vec.Vec (Slice MergeFrag)) (counts : List Std.U32) (sums : SumsOf counts grouped.frag_start.val)
    (fits : tables.val.length + counts.length < Std.Usize.max) :
    Gives (place_all par storage shards grouped inputs tables) fun r => ∃ (final : List MergeFrag) (new : List (Slice MergeFrag)),
      r.2.1.val.length = shards.val.length ∧ (∀ (sh : Std.Usize) (shard : Shard), shards.val[sh.val]? = some shard →
        ∃ after, r.2.1.val[sh.val]? = some after ∧ Shard.place shard sh grouped inputs (writerOf final) = ok after) ∧
      r.1.val = tables.val ++ new ∧ new.length = counts.length ∧ ∀ (i : Nat) (t : Slice MergeFrag), new[i]? = some t → TableOf final grouped.frag_start.val i t := by
  have long := sums.1
  have starts : (alloc.vec.Vec.deref grouped.frag_start).val = grouped.frag_start.val := by simp [alloc.vec.Vec.deref]
  have rising {i j : Nat} {s e : Std.Usize} (le : i ≤ j) (hs : grouped.frag_start.val[i]? = some s) (he : grouped.frag_start.val[j]? = some e) : s.val ≤ e.val := by
    rw [sums.2 i s hs,sums.2 j e he]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [List.take_add,List.map_append,List.sum_append]
    exact Nat.le_add_right _ _
  unfold place_all
  refine Gives.step fun o last => Gives.step fun total expected => Gives.step fun frags made_ => ?_
  have total_ : grouped.frag_start.val.getLast? = some total := by
    have last : ok (alloc.vec.Vec.deref grouped.frag_start).val.getLast? = ok o := last
    have := result_same last
    rw [starts] at this
    rw [this]
    cases o with
    | none => simp [core.option.Option.expect] at expected
    | some t => simp only [core.option.Option.expect] at expected; rw [result_same expected]
  have size : frags.val.length = total.val := by
    simp only [bald_input_storage.LinkStorage.with_arena,place_all.closure.Insts.CoreOpsFunctionFnOnceTupleMut8LinkArenaMut5SliceMergeFrag,
      place_all.closure.Insts.CoreOpsFunctionFnOnceTupleMut8LinkArenaMut5SliceMergeFrag.call_once,bald_input_storage.LinkArena.slice_parallel_prefault,uncurry,bind_ok] at made_
    rw [← result_same made_]
    simp
  refine Gives.step fun p placed_ => ?_
  obtain ⟨shards1,frags1⟩ := p
  obtain ⟨many,long_,each⟩ := place_shards_sound _ _ _ _ _ _ placed_
  dsimp only at many long_ each
  have inside : ∀ s ∈ grouped.frag_start.val, s.val ≤ frags1.val.length := by
    intro s ms
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp ms
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    rw [List.getLast?_eq_getElem?] at total_
    rw [long_,size]
    exact rising (by omega) at_ total_
  obtain ⟨cut,run,new,all_,count,tables_⟩ := cut_tables_sound frags1 (alloc.vec.Vec.deref grouped.frag_start) tables (by rw [starts]; omega)
    (fun s at_ => by rw [starts] at at_; simpa using sums.2 0 s at_) (fun i s e hs he => by rw [starts] at hs he; exact rising (Nat.le_succ i) hs he)
    (by rw [starts]; exact inside) (by rw [starts]; omega)
  simp only [uncurry,run,bind_ok]
  rw [starts] at count tables_
  exact Gives.ret ⟨frags1.val,new,many,each,all_,by omega,tables_⟩

#print axioms place_sound
#print axioms place_shards_sound
#print axioms place_all_sound
end bald_layout_bin_merge_dedup
