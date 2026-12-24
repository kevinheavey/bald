import MergeReal
import MergeShardRuns

/-! A shard returns with the merges that `dedup_named` runs, if it returns with the simple ones of `every_shard_ends`. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

/-- One round of a loop that returns. -/
theorem round {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {r : β} (ran : loop body x = ok r) :
    ∃ c, body x = ok c ∧ match c with | cont y => loop body y = ok r | done y => y = r := by
  rw [loop.eq_1] at ran
  obtain ⟨c,run,rest⟩ := bound ran
  refine ⟨c,run,?_⟩
  cases c with
  | cont y => exact rest
  | done y => simpa using rest

/-- Step over a computation whose value is known. -/
theorem Ends.take {α β : Type} {m : Result α} {x : α} {f : α → Result β} {post : β → Prop} (is : m = ok x) (rest : Ends (f x) post) : Ends (m >>= f) post := by
  rw [is]; simpa using rest

/-- Two merges that agree step by step agree on a shard. -/
theorem merge_shard_follows {M1 M2 : Type} {one : SectionMerge M1} {two : SectionMerge M2} {n : Std.Usize} (i : ShardInputs n) (sh : Std.Usize) (names : Nat) (R : M1 → M2 → Prop)
    (follow : ∀ (m1 : M1) (m2 : M2) (slot : Std.Usize) (own long off) (sec start : Std.Usize) (align top : Std.U64) (r : Std.U64 × M1), shard_part i.scans sec sh = ok (own,long,off) →
      (∃ id ∈ i.tables.val, sec.val = place id) → slot.val < names → R m1 m2 →
      one.merge m1 slot (own,long) sec start align top = ok r → ∃ m, two.merge m2 slot (own,long) sec start align top = ok (r.1,m) ∧ R r.2 m)
    (ends aligns : Slice Std.U64) (long : ends.val.length = names) {m1 : M1} {m2 : M2} (rel : R m1 m2) {r} (ran : merge_shard one sh i ends aligns m1 = ok r) :
    ∃ m, merge_shard two sh i ends aligns m2 = ok (r.1,r.2.1,m) ∧ R r.2.2 m := by
  unfold merge_shard at ran ⊢
  dsimp only at ran ⊢
  unfold merge_shard_loop at ran ⊢
  suffices Ends _ fun x : Slice Std.U64 × Slice Std.U64 × M2 => x.1 = r.1 ∧ x.2.1 = r.2.1 ∧ R r.2.2 x.2.2 by
    obtain ⟨⟨a,b,m⟩,run,rfl,rfl,rel⟩ := this
    exact ⟨m,run,rel⟩
  refine Ends.loops (fun x : core.ops.range.Range Std.Usize × Slice Std.U64 × Slice Std.U64 × M2 => ∃ m1, x.2.1.val.length = names ∧ R m1 x.2.2.2 ∧ loop (fun (x : core.ops.range.Range Std.Usize × Slice Std.U64 × Slice Std.U64 × M1) => merge_shard_loop.body one sh i.tables i.starts i.scans i.names i.aligns x.1 x.2.1 x.2.2.1 x.2.2.2)
      (x.1,x.2.1,x.2.2.1,m1) = ok r) (fun x => x.1.end.val - x.1.start.val) ?_ ⟨m1,long,rel,ran⟩
  rintro ⟨range,ends1,aligns1,m2⟩ ⟨m1,long,rel,ran⟩
  dsimp only at long rel ran
  obtain ⟨c,run,rest⟩ := round ran
  unfold merge_shard_loop.body at run ⊢
  dsimp only [uncurry] at run ⊢
  obtain ⟨⟨o,range1⟩,next,run⟩ := bound run
  have go := next_range _ next
  rw [next]
  simp only [bind_ok]
  dsimp only at run go
  cases o with
  | none =>
    obtain rfl := (show done _ = c by simpa using run)
    dsimp only at rest
    subst rest
    exact Ends.ret ⟨rfl,rfl,rel⟩
  | some table =>
    obtain ⟨rfl,lt,next_,same⟩ := go.2 _ rfl
    obtain ⟨id,h1,run⟩ := bound run
    obtain ⟨sec,h2,run⟩ := bound run
    obtain ⟨⟨own,longs,offset⟩,h3,run⟩ := bound run
    obtain ⟨b,h4,run⟩ := bound run
    refine Ends.take h1 (Ends.take h2 (Ends.take h3 (Ends.take h4 ?_)))
    have less : range1.end.val - range1.start.val < range.end.val - range.start.val := by rw [same]; omega
    cases b with
    | true =>
      obtain rfl := (show cont _ = c by simpa using run)
      exact Ends.ret ⟨⟨m1,long,rel,rest⟩,less⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run
      obtain ⟨ni,h5,run⟩ := bound run
      obtain ⟨slot,h6,run⟩ := bound run
      obtain ⟨align,h7,run⟩ := bound run
      obtain ⟨old,h8,run⟩ := bound run
      obtain ⟨most,h9,run⟩ := bound run
      obtain ⟨aligns2,h10,run⟩ := bound run
      obtain ⟨first,h11,run⟩ := bound run
      obtain ⟨start,h12,run⟩ := bound run
      obtain ⟨top,h13,run⟩ := bound run
      obtain ⟨r1,h14,run⟩ := bound run
      obtain ⟨m2',h15,rel'⟩ := follow m1 m2 slot own longs offset sec start align top r1 h3 ⟨id,List.mem_of_getElem? (at_slice id h1),(index_place id).gives' sec h2⟩
        (by rw [← long]; exact (List.getElem?_eq_some_iff.mp (at_slice top h13)).1) rel h14
      obtain ⟨ends2,h16,run⟩ := bound run
      obtain rfl := (show cont _ = c by simpa using run)
      exact Ends.take h5 (Ends.take h6 (Ends.take h7 (Ends.take h8 (Ends.take h9 (Ends.take h10 (Ends.take h11 (Ends.take h12 (Ends.take h13 (Ends.take h15 (Ends.take h16
        (Ends.ret ⟨⟨r1.2,by dsimp only; rw [(set_slice _ h16).2,List.length_set]; exact long,rel',rest⟩,less⟩)))))))))))

theorem vec_index {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize]
  split
  · rename_i no; have := no.symm.trans (show v.val[i.val]? = some x from h); simp at this
  · rename_i y eq; rw [show v.val[i.val]? = some y from eq] at h; cases h; rfl

/-- Slicing gives the window. -/
theorem window_slices {α : Type} {l : Slice α} {start len : Std.Usize} {w : Slice α} (ran : window l start.val len.val = ok w) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) l { start := start } = ok s ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := len } = ok w := by
  unfold window at ran
  split at ran
  · rename_i inside
    have is := (show _ = w by simpa using ran)
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]
    rw [ite_eq_left (by show start.val ≤ l.len.val; simp; omega)]
    refine ⟨_,rfl,?_⟩
    rw [ite_eq_left (by show len.val ≤ _; simp; omega)]
    rw [← is]
    congr 1
    apply Slice.ext
    simp [List.slice]
  · simp at ran

theorem mut_at {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} (lt : i.val < v.val.length) : ∃ x back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x,back) ∧
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  have here := vec_index (List.getElem?_eq_getElem lt)
  have run : ∃ r, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok r := by
    rw [alloc.vec.Vec.index_mut_slice_index]
    unfold alloc.vec.Vec.index_mut_usize
    rw [alloc.vec.Vec.index_slice_index] at here
    rw [here]
    exact ⟨_,bind_tc_ok _ _⟩
  obtain ⟨⟨x,back⟩,run⟩ := run
  exact ⟨x,back,run,got_mut _ run⟩

theorem slice_at {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : s.val[i.val]? = some x) : Slice.index_usize s i = ok x := by
  simp only [Slice.index_usize]
  split
  · rename_i no; have := no.symm.trans (show s.val[i.val]? = some x from h); simp at this
  · rename_i y eq; rw [show s.val[i.val]? = some y from eq] at h; cases h; rfl

/-- The tables of the shard are those of the simple merge, and there is a place for each name. -/
structure SameHashed (data : Slice (Slice Std.U8)) (results : Slice Cell) (hashed2 : Bool) (names : Nat) (a : Tables long_table.Table Unit) (b : HashedMerge) : Prop where
  data_ : b.data = data
  results_ : b.results = results
  hashed2_ : b.hashed2 = hashed2
  long : b.tables.val.length = names
  writes : ∀ w, b.writes = some w → w.val.length = names
  tables : ∀ v t, b.tables.val[v]? = some t → a.table v = t

theorem hashed_follows {data : Slice (Slice Std.U8)} {results : Slice Cell} {hashed2 : Bool} {names : Nat} {a : Tables long_table.Table Unit} {b : HashedMerge} {slot : Std.Usize} {own long}
    {sec start : Std.Usize} {align top : Std.U64} {r} (known : sec.val < data.val.length) (inside : slot.val < names) (rel : SameHashed data results hashed2 names a b)
    (ran : (hashedMerge (⟨fun s _ _ _ => ok s⟩ : Sink Unit) hashed2 (bytesIn data) results).merge a slot (own,long) sec start align top = ok r) :
    ∃ m, HashedMerge.Insts.Bald_layout_bin_merge_shardSectionMerge.merge b slot (own,long) sec start align top = ok (r.1,m) ∧ SameHashed data results hashed2 names r.2 m := by
  dsimp only [hashedMerge] at ran
  obtain ⟨out,window_,ran⟩ := bound ran
  obtain ⟨⟨t,top1,s⟩,loop_,ran⟩ := bound ran
  obtain rfl := (show (top1,a.put slot.val t s) = r by simpa using ran)
  obtain ⟨s1,h1,h2⟩ := window_slices (len := Slice.len own) (by simpa using window_)
  suffices Ends _ fun x : Std.U64 × HashedMerge => x.1 = top1 ∧ SameHashed data results hashed2 names (a.put slot.val t s) x.2 by
    obtain ⟨⟨top2,m⟩,run,rfl,same⟩ := this
    exact ⟨m,run,same⟩
  obtain ⟨table,back,h3,h4,put⟩ := mut_at (v := b.tables) (i := slot) (by rw [rel.long]; exact inside)
  obtain ⟨bytes,h5⟩ : ∃ bytes, data.val[sec.val]? = some bytes := ⟨_,List.getElem?_eq_getElem known⟩
  have bytes_ : bytesIn data sec.val = bytes := by unfold bytesIn; rw [h5]; rfl
  have table_ := rel.tables _ _ h4
  rw [bytes_,table_] at loop_
  -- What is stored for the name.
  have next (w) (writes : ∀ x, w = some x → x.val.length = names) : SameHashed data results hashed2 names (a.put slot.val t s) { b with tables := back t, writes := w } := by
    refine ⟨rel.data_,rel.results_,rel.hashed2_,by dsimp only; rw [put,List.length_set]; exact rel.long,writes,fun v t' at_ => ?_⟩
    dsimp only at at_
    rw [put,List.getElem?_set] at at_
    simp only [Tables.put]
    split at at_
    · rename_i eq
      split at at_
      · rw [ite_eq_left eq.symm]; exact Option.some.inj at_
      · cases at_
    · rename_i ne
      rw [ite_eq_right (fun e => ne e.symm)]
      exact rel.tables v t' at_
  unfold HashedMerge.Insts.Bald_layout_bin_merge_shardSectionMerge.merge
  refine Ends.take (by rw [rel.results_]; exact h1) (Ends.take h2 (Ends.take (by rw [rel.data_]; exact slice_at h5) (Ends.take h3 ?_)))
  dsimp only
  cases w : b.writes with
  | none =>
    refine Ends.take (x := (none,t,top1)) (by simp only [merge_hashed,rel.hashed2_]; rw [loop_]; simp) ?_
    exact Ends.ret ⟨rfl,next none (by simp)⟩
  | some writes =>
    have size := rel.writes _ w
    obtain ⟨v,back1,h6,_,put1⟩ := mut_at (v := writes) (i := slot) (by rw [size]; exact inside)
    refine Ends.take h6 (Ends.take (x := (some v,t,top1)) (by simp only [merge_hashed,rel.hashed2_]; rw [loop_]; simp) ?_)
    exact Ends.ret ⟨rfl,next _ fun x eq => by cases eq; dsimp only; rw [put1,List.length_set]; exact size⟩

#print axioms merge_shard_follows
#print axioms window_slices
#print axioms hashed_follows
#print axioms round
end bald_layout_bin_merge_dedup
