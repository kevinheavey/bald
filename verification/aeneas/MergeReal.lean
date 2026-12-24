import MergeSections

/-! The merges that `dedup_frags` runs. `ExactMerge` and `HashedMerge` pick the results of a section and the table of its name,
and call the loops. So `merge_shard_sound` holds for them. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

theorem from_words {α : Type} {l : Slice α} {a : Std.Usize} :
    Gives (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) l { start := a }) fun w => w.val = l.val.drop a.val := by
  intro w ran
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at ran
  split at ran
  · have := (show _ = w by simpa using ran)
    rw [← this]; simp
  · simp at ran

theorem to_words {α : Type} {l : Slice α} {b : Std.Usize} :
    Gives (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) l { «end» := b }) fun w => w.val = l.val.take b.val := by
  intro w ran
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at ran
  split at ran
  · have := (show _ = w by simpa using ran)
    rw [← this]; simp [List.slice]
  · simp at ran

/-- The bytes of a section, by its number. -/
def bytesIn (data : Slice (Slice Std.U8)) (sec : Nat) : Slice Std.U8 := (data.val[sec]?).getD (Slice.from [] (by simp))

/-- What a merge keeps for the names other than its own. -/
theorem kept_tables {T : Type} {P : T → Prop} {v w : alloc.vec.Vec T} {t : T} {mine other : Nat} (is : w.val = v.val.set mine t) (ne : other ≠ mine)
    (h : ∀ x, v.val[other]? = some x → P x) : ∀ x, w.val[other]? = some x → P x := by
  intro x at_
  rw [is,List.getElem?_set_ne (fun e => ne e.symm)] at at_
  exact h x at_

theorem new_table {T : Type} {P : T → Prop} {v w : alloc.vec.Vec T} {t : T} {mine : Nat} (is : w.val = v.val.set mine t) (h : P t) :
    ∀ x, w.val[mine]? = some x → P x := by
  intro x at_
  rw [is,List.getElem?_set] at at_
  split at at_
  · split at at_
    · cases at_; exact h
    · cases at_
  · rename_i no; exact absurd rfl no

/-- What stays the same while a shard merges, and what its tables know. -/
def HashedHolds (data : Slice (Slice Std.U8)) (results : Slice Cell) (hashed2 : Bool) (m : HashedMerge) (v : Nat) (kept : List (Owned Hashes)) : Prop :=
  m.data = data ∧ m.results = results ∧ m.hashed2 = hashed2 ∧ ∀ t, m.tables.val[v]? = some t → Among (Known kept) t.slots

theorem hashed_real (data : Slice (Slice Std.U8)) (results : Slice Cell) (hashed2 : Bool) :
    Honest HashedMerge.Insts.Bald_layout_bin_merge_shardSectionMerge (results.val.map fun w => w.1.val) (2^31 + 1) Sound
      (fun x => Placed hashed2 (bytesIn data x.section.val) x.long x.align.val) (HashedHolds data results hashed2) := by
  refine ⟨fun m x cost start slot top kept ready start_ slot_ room known => ?_⟩
  obtain ⟨pow,size,sized,cheap⟩ := ready
  dsimp only [HashedMerge.Insts.Bald_layout_bin_merge_shardSectionMerge]
  unfold HashedMerge.Insts.Bald_layout_bin_merge_shardSectionMerge.merge
  dsimp only
  refine Gives.step fun s1 first => Gives.step fun out second => Gives.step fun bytes bytes_ => Gives.step fun pair got_ => ?_
  have first := from_words s1 first
  have second := to_words out second
  have bytes_ := at_slice bytes bytes_
  obtain ⟨table,back⟩ := pair
  obtain ⟨here,put⟩ := got_mut _ got_
  dsimp only at here put
  -- The loop, whether the writes are recorded or not.
  have loop :
      Gives (dedup_hashed (decide (x.align.val ≠ 1)) m.hashed2 (⟨fun s _ _ _ => ok s⟩ : Sink Unit) (x.own,x.long) bytes table out x.align top ()) fun r =>
        top.val ≤ r.2.1.val ∧ r.2.1.val ≤ top.val + cost ∧
        ∀ m' : HashedMerge, m'.data = m.data → m'.results = m.results → m'.hashed2 = m.hashed2 → m'.tables.val = m.tables.val.set slot.val r.1 →
          (r.2.1.val < 2^31 + 1 → ∃ after, kept <:+ after ∧ Book after r.2.1.val ∧
            Found (Placed hashed2 (bytesIn data x.section.val) x.long x.align.val) x.own.val ((results.val.map fun w => w.1.val).drop x.start) after ∧
              HashedHolds data results hashed2 m' x.output after) ∧
          ∀ other ≠ x.output, ∀ old, HashedHolds data results hashed2 m other old → HashedHolds data results hashed2 m' other old := by
    intro r ran
    obtain ⟨up,most,good⟩ := dedup_hashed_sound _ (decide (x.align.val ≠ 1)) m.hashed2 x.own x.long bytes table out x.align top () size sized pow (by simp) kept
      (fun le => ⟨(known (by omega)).1,(known (by omega)).2.2.2.2 table (by rw [← slot_]; exact here)⟩) (by omega) r ran
    refine ⟨up,by omega,fun m' d' r' h' t' => ⟨fun lim => ?_,fun other ne old holds => ?_⟩⟩
    · obtain ⟨book,md,mr,mh,_⟩ := known (by omega)
      obtain ⟨after,merged,book',knows⟩ := good (by omega)
      have words : out.val.map (fun w => w.1.val) = ((results.val.map fun w => w.1.val).drop x.start).take x.own.val.length := by
        rw [second,first,mr,start_]; simp [List.map_take,List.map_drop]
      have same : bytesIn data x.section.val = bytes := by unfold bytesIn; rw [← md,bytes_]; rfl
      rw [words,mh,← same] at merged
      rw [slot_] at t'
      exact ⟨after,merged.grows,book',found_from merged,d'.trans md,r'.trans mr,h'.trans mh,new_table t' knows⟩
    · obtain ⟨md,mr,mh,tables⟩ := holds
      rw [slot_] at t'
      exact ⟨d'.trans md,r'.trans mr,h'.trans mh,kept_tables t' ne tables⟩
  cases w : m.writes with
  | none =>
    dsimp only [merge_hashed]
    refine Gives.step fun r ran => ?_
    obtain ⟨⟨table1,top1,_⟩,inner,ran⟩ := bound ran
    obtain ⟨up,most,rest⟩ := loop _ inner
    obtain rfl := (show _ = r by simpa using ran)
    exact Gives.ret ⟨up,most,rest _ rfl rfl rfl (put _)⟩
  | some writes =>
    dsimp only [merge_hashed]
    refine Gives.step fun two _ => ?_
    refine Gives.step fun r ran => ?_
    obtain ⟨⟨table1,top1,_⟩,inner,ran⟩ := bound ran
    obtain ⟨up,most,rest⟩ := loop _ inner
    obtain rfl := (show _ = r by simpa using ran)
    exact Gives.ret ⟨up,most,rest _ rfl rfl rfl (put _)⟩

/-- What the list of entries that stands for a `hashbrown` table knows. -/
def Lists (t : List (List Std.U8 × Std.U32)) (b : Bytes) (o : Nat) : Prop := ∃ e ∈ t, e.1 = b ∧ e.2.val = o

/-- Whichever entry the table gives, it has the bytes and fits the alignment. -/
theorem found_honest (own : Slice FragScan) (results : Slice ExactResult) (data : Slice Std.U8) : HonestTable (merge_exact.found own results) data Lists := by
  refine ⟨fun t h start frag align top _ => ?_⟩
  dsimp only [merge_exact.found]
  split
  · rename_i e found
    refine Gives.ret (.inl ⟨rfl,⟨e.2,rfl,?_,?_⟩,fun b o h => h⟩)
    all_goals
      have fits := List.find?_some found
      simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
    · exact ⟨e,List.mem_of_find?_eq_some found,fits.1.1,rfl⟩
    · exact fits.1.2
  · split
    · exact fun r bad => by simp at bad
    · refine Gives.step fun fresh up => Gives.ret (.inr ⟨rfl,up,fun b o h => ?_⟩)
      obtain ⟨e,me,rfl,rfl⟩ := h
      rcases List.mem_cons.mp me with rfl | me
      · exact .inr ⟨rfl,rfl⟩
      · exact .inl ⟨e,me,rfl,rfl⟩

/-- The same for the tables that compare bytes. -/
def ExactHolds (data : Slice (Slice Std.U8)) (results : Slice ExactResult) (m : ExactMerge) (v : Nat) (kept : List (Owned Bytes)) : Prop :=
  m.data = data ∧ m.results = results ∧ ∀ t, m.tables.val[v]? = some t → ∀ b o, Lists t b o → ∃ e ∈ kept, e.key = b ∧ e.out = o ∧ e.len = b.length

theorem exact_real (data : Slice (Slice Std.U8)) (results : Slice ExactResult) :
    Honest ExactMerge.Insts.Bald_layout_bin_merge_shardSectionMerge (results.val.map fun w => w.1.val) (2^32) Sound
      (fun x => PlacedExact (bytesIn data x.section.val) x.long x.align.val) (ExactHolds data results) := by
  refine ⟨fun m x cost start slot top kept ready start_ slot_ room known => ?_⟩
  obtain ⟨pow,size,sized,cheap⟩ := ready
  dsimp only [ExactMerge.Insts.Bald_layout_bin_merge_shardSectionMerge]
  unfold ExactMerge.Insts.Bald_layout_bin_merge_shardSectionMerge.merge
  dsimp only
  refine Gives.step fun s1 first => Gives.step fun out second => Gives.step fun bytes bytes_ => Gives.step fun pair got_ => ?_
  have first := from_words s1 first
  have second := to_words out second
  have bytes_ := at_slice bytes bytes_
  obtain ⟨table,back⟩ := pair
  obtain ⟨here,put⟩ := got_mut _ got_
  dsimp only at here put
  have loop :
      Gives (dedup_exact (decide (x.align.val ≠ 1)) (merge_exact.found x.own out) (⟨fun s _ _ _ => ok s⟩ : Sink Unit) (x.own,x.long) bytes table out x.align top ()) fun r =>
        top.val ≤ r.2.1.val ∧ r.2.1.val ≤ top.val + cost ∧
        ∀ m' : ExactMerge, m'.data = m.data → m'.results = m.results → m'.tables.val = m.tables.val.set slot.val r.1 →
          (r.2.1.val < 2^32 → ∃ after, kept <:+ after ∧ Book after r.2.1.val ∧
            Found (PlacedExact (bytesIn data x.section.val) x.long x.align.val) x.own.val ((results.val.map fun w => w.1.val).drop x.start) after ∧
              ExactHolds data results m' x.output after) ∧
          ∀ other ≠ x.output, ∀ old, ExactHolds data results m other old → ExactHolds data results m' other old := by
    intro r ran
    obtain ⟨up,most,good⟩ := dedup_exact_sound _ _ (decide (x.align.val ≠ 1)) x.own x.long bytes Lists (found_honest ..) table out x.align top () size sized pow
      (by simp) kept (fun lt => ⟨(known lt).1,(known lt).2.2.2 table (by rw [← slot_]; exact here)⟩) (by omega) r ran
    refine ⟨up,by omega,fun m' d' r' t' => ⟨fun lim => ?_,fun other ne old holds => ?_⟩⟩
    · obtain ⟨book,md,mr,_⟩ := known (by omega)
      obtain ⟨after,merged,book',knows⟩ := good lim
      have words : out.val.map (fun w => w.1.val) = ((results.val.map fun w => w.1.val).drop x.start).take x.own.val.length := by
        rw [second,first,mr,start_]; simp [List.map_take,List.map_drop]
      have same : bytesIn data x.section.val = bytes := by unfold bytesIn; rw [← md,bytes_]; rfl
      rw [words,← same] at merged
      rw [slot_] at t'
      exact ⟨after,merged.grows,book',found_from merged,d'.trans md,r'.trans mr,new_table t' knows⟩
    · obtain ⟨md,mr,tables⟩ := holds
      rw [slot_] at t'
      exact ⟨d'.trans md,r'.trans mr,kept_tables t' ne tables⟩
  cases w : m.writes with
  | none =>
    dsimp only [merge_exact]
    refine Gives.step fun r ran => ?_
    obtain ⟨⟨table1,top1,_⟩,inner,ran⟩ := bound ran
    obtain ⟨up,most,rest⟩ := loop _ inner
    obtain rfl := (show _ = r by simpa using ran)
    exact Gives.ret ⟨up,most,rest _ rfl rfl (put _)⟩
  | some writes =>
    dsimp only [merge_exact]
    refine Gives.step fun two _ => ?_
    refine Gives.step fun r ran => ?_
    obtain ⟨⟨table1,top1,_⟩,inner,ran⟩ := bound ran
    obtain ⟨up,most,rest⟩ := loop _ inner
    obtain rfl := (show _ = r by simpa using ran)
    exact Gives.ret ⟨up,most,rest _ rfl rfl (put _)⟩

#print axioms hashed_real
#print axioms found_honest
#print axioms exact_real
end bald_layout_bin_merge_dedup
