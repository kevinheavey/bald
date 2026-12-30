import PairRounds

/-! The queue of turns in the run of the link in `PairWitness`. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_lazy_table bald_resolve_extract_pipeline.bald_resolve_lazy_providers
open LinkResolve (Object Defn Demand Served Offers Provides Shelf Place Lazy demands)
namespace PairWitness
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open DrainRun DrainStep ScanReplay AppendRows
open ProviderPick (number several label)
open ScanWitness (vec mem nameRef spelt Visit Waiting Chosen unroll_loop)

abbrev Entries := core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut SeedNeeds.Entry)
abbrev next_mut := core.iter.adapters.enumerate.IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut SeedNeeds.Entry)

theorem mut_end (s : Slice SeedNeeds.Entry) (k : Nat) (n : Std.Usize) (over : s.val.length ≤ k) : ∃ restore, next_mut ⟨⟨s, k⟩, n⟩ = ok (none, ⟨⟨s, k⟩, n⟩, restore) := by
  have stop : (core.iter.traits.iterator.IteratorSliceIterMut SeedNeeds.Entry).next ⟨s, k⟩ = ok (none, ⟨s, k⟩, fun it _ => it) := by
    show core.slice.iter.IteratorIterMut.next _ = _
    unfold core.slice.iter.IteratorIterMut.next
    rw [dite_eq_right (by show ¬ k < s.val.length; omega)]
  apply Exists.intro
  unfold next_mut core.iter.adapters.enumerate.IteratorEnumerate.next_mut
  exact (Straight.pass stop _).trans rfl

theorem mut_first (s : Slice SeedNeeds.Entry) (q : SeedNeeds.Entry) (one_ : s.val = [q]) : ∃ restore, next_mut ⟨⟨s, 0⟩, 0#usize⟩ = ok (some (0#usize, q), ⟨⟨s, 1⟩, 1#usize⟩, restore) := by
  obtain ⟨back, stop⟩ : ∃ back, (core.iter.traits.iterator.IteratorSliceIterMut SeedNeeds.Entry).next ⟨s, 0⟩ = ok (some q, ⟨s, 1⟩, back) := by
    apply Exists.intro
    show core.slice.iter.IteratorIterMut.next _ = _
    unfold core.slice.iter.IteratorIterMut.next
    rw [dite_eq_left (show 0 < s.len.val by show 0 < s.val.length; rw [one_]; exact Nat.one_pos)]
    have get : s.val[0]'(by rw [one_]; exact Nat.one_pos) = q := by simp [one_]
    exact congrArg (fun x => ok (some x, _, _)) get
  obtain ⟨n, add, -, en⟩ := Straight.plusSize 0#usize 1#usize (by show 0 + 1 ≤ _; scalar_tac)
  have en : n = 1#usize := UScalar.eq_of_val_eq en
  subst en
  apply Exists.intro
  unfold next_mut core.iter.adapters.enumerate.IteratorEnumerate.next_mut
  refine (Straight.pass stop _).trans ?_
  exact (Straight.pass add _).trans rfl

/-- The part of the queue behind `head`. -/
theorem cuts (q : Slice SeedNeeds.Entry) (head : Std.Usize) (le : head.val ≤ q.val.length) :
    ∃ s back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice SeedNeeds.Entry) q { start := head } = ok (s, back) ∧ s.val = q.val.drop head.val := by
  refine ⟨q.drop head, _, by
    unfold core.slice.index.Slice.index_mut
    show core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut _ _ = _
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
    rw [ite_eq_left (by show head.val ≤ q.val.length; exact le)], by simp⟩

/-- A loaded member that asks for nothing leaves the queue as it is. -/
theorem moves_none (t : LazyTable) (q : Slice SeedNeeds.Entry) (fl : Slice Bool) (s : ScanWitness.Scan) (v : Visit) (k : Std.U32) (i j head : Std.Usize) (full : head.val = q.val.length) :
    ∃ q', bald_resolve_extract_drain.wait_for_next_visits members t () (q, fl) s (v, k, i) (j, head) = ok (q', s) ∧ q'.val = q.val := by
  obtain ⟨c, back, cut, ec⟩ := cuts q head (Nat.le_of_eq full)
  obtain ⟨restore, stop⟩ := mut_end c 0 0#usize (by rw [ec, full]; simp)
  have run : ∃ q', bald_resolve_extract_drain.wait_for_next_visits members t () (q, fl) s (v, k, i) (j, head) = ok (q', s) := by
    refine ⟨back (restore ⟨⟨c, 0⟩, 0#usize⟩ none).iter.slice, ?_⟩
    unfold bald_resolve_extract_drain.wait_for_next_visits
    refine (Straight.pass (x := t.order) rfl _).trans ?_
    refine (Straight.pass cut _).trans ?_
    refine (Straight.pass (x := ((⟨c, 0⟩ : core.slice.iter.IterMut SeedNeeds.Entry), core.slice.iter.IterMut.slice)) rfl _).trans ?_
    refine (Straight.pass (x := ((⟨⟨c, 0⟩, 0#usize⟩ : Entries), core.iter.adapters.enumerate.Enumerate.iter)) rfl _).trans ?_
    refine (Straight.pass (x := (s, restore ⟨⟨c, 0⟩, 0#usize⟩ none)) ?_ _).trans rfl
    unfold bald_resolve_extract_drain.wait_for_next_visits_loop
    rw [unroll_loop]
    refine (Straight.pass (x := ControlFlow.done (s, restore ⟨⟨c, 0⟩, 0#usize⟩ none)) ?_ _).trans rfl
    unfold bald_resolve_extract_drain.wait_for_next_visits_loop.body
    exact (Straight.pass stop _).trans rfl
  obtain ⟨q', run⟩ := run
  obtain ⟨rows, each, eq, -⟩ := ScanWait.waits_exact (σ := Unit) members () _ _ _ run
  refine ⟨q', run, ?_⟩
  rw [full, List.drop_length] at each
  cases each
  rw [eq, full]; simp

/-- The first visit of the last archive after input 1 is loaded. -/
theorem visit_last : order.next_sweep 3#usize (near_visit, 0#u32) 1#usize = ok (last_visit, 0#u32) := by
  have r : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) order.rank 3#usize = ok 5#u32 := by
    rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, order, vec]
  have a : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) order.start 3#usize = ok 2#u32 := by
    rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, order, vec]
  have visit_ : order.next_visit 3#usize near_visit = ok last_visit := by
    unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.next_visit
    refine (Straight.pass r _).trans ((Straight.pass a _).trans ?_)
    refine (Straight.pass (x := Ordering.eq) (by rfl) _).trans ?_
    refine (Straight.pass (x := 0#u32) (by rfl) _).trans ?_
    obtain ⟨z, p1, p2, ez⟩ := Straight.plus32 0#u32 0#u32 (by decide)
    have ez : z = 0#u32 := UScalar.eq_of_val_eq ez
    subst ez
    exact (Straight.pass (x := 0#u32) (by first | exact p1 | exact congrArg ok p2) _).trans rfl
  unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.next_sweep
  refine (Straight.pass visit_ _).trans ?_
  exact (Straight.pass (x := false) rfl _).trans rfl

/-- The turn of the reference of input 1. -/
def later_turn : ScanTurn.Spot := ⟨1, 3, last_visit, 0#u32⟩

/-- The reference of input 1 waits for the next archive. -/
theorem moves_one (t : LazyTable) (order_ : t.order = order) (q : Slice SeedNeeds.Entry) (eq : q.val = [ask, next]) (fl : Slice Bool) (off : fl.val[3]? = some false)
    (w : Waiting) (good : ScanTurn.Held order w []) (small : w.buckets.val.length < Usize.max) (d : ServeScan.Names) :
    ∃ q' u, bald_resolve_extract_drain.wait_for_next_visits members t () (q, fl) (scanned w near_visit d) (near_visit, 0#u32, 0#usize) (1#usize, 1#usize) =
      ok (q', scanned u near_visit d) ∧ q'.val = [ask, next] ∧ ScanTurn.Held order u [later_turn] := by
  have none_ : ScanQueue.waits w = [] := good.same.eq_nil
  obtain ⟨u, push, good', perm, -⟩ := ScanQueue.push_exact w good.good last_visit 0#u32 3#usize 1#usize (by decide) (by decide)
    (by rw [none_]; show 0 < _; scalar_tac) (.inl small)
  have held : ScanTurn.Held order u [later_turn] := by
    refine ⟨good', by rw [none_] at perm; exact perm, fun x hx => ?_⟩
    cases List.mem_singleton.mp hx
    exact ⟨by decide, by decide, by rw [length_.1]; decide, (ranks 3 (by decide)).symm, first.2.2.2.1.symm⟩
  obtain ⟨c, back, cut, ec⟩ := cuts q 1#usize (by rw [eq]; decide)
  have ec : c.val = [next] := by rw [ec, eq]; rfl
  obtain ⟨restore, start⟩ := mut_first c next ec
  obtain ⟨restore', stop⟩ := mut_end c 1 1#usize (by rw [ec]; decide)
  have waits_ : bald_resolve_extract_drain.wait (σ := Unit) w () fl (last_visit, 0#u32) 3#usize 1#usize = ok (u, ()) := by
    unfold bald_resolve_extract_drain.wait
    refine (Straight.pass (x := false) ?_ _).trans ?_
    · simp [Slice.index_usize, off]
    · exact (Straight.pass push _).trans rfl
  have run : ∃ q', bald_resolve_extract_drain.wait_for_next_visits members t () (q, fl) (scanned w near_visit d) (near_visit, 0#u32, 0#usize) (1#usize, 1#usize) =
      ok (q', scanned u near_visit d) := by
    apply Exists.intro
    unfold bald_resolve_extract_drain.wait_for_next_visits
    refine (Straight.pass (x := order) (congrArg ok order_) _).trans ?_
    refine (Straight.pass cut _).trans ?_
    refine (Straight.pass (x := ((⟨c, 0⟩ : core.slice.iter.IterMut SeedNeeds.Entry), core.slice.iter.IterMut.slice)) rfl _).trans ?_
    refine (Straight.pass (x := ((⟨⟨c, 0⟩, 0#usize⟩ : Entries), core.iter.adapters.enumerate.Enumerate.iter)) rfl _).trans ?_
    refine (Straight.pass (x := (scanned u near_visit d, restore (restore' ⟨⟨c, 1⟩, 1#usize⟩ none) (some (0#usize, next)))) ?_ _).trans ?_
    · unfold bald_resolve_extract_drain.wait_for_next_visits_loop
      rw [unroll_loop]
      refine (Straight.pass (x := ControlFlow.cont ((⟨⟨c, 1⟩, 1#usize⟩ : Entries), (fun e => restore e (some (0#usize, next))), scanned u near_visit d)) ?_ _).trans ?_
      · unfold bald_resolve_extract_drain.wait_for_next_visits_loop.body
        refine (Straight.pass start _).trans ?_
        obtain ⟨z, p1, p2, ez⟩ := Straight.plusSize 1#usize 0#usize (by show 1 + 0 ≤ _; scalar_tac)
        have ez : z = 1#usize := UScalar.eq_of_val_eq ez
        subst ez
        refine (Straight.pass (x := 1#usize) (by first | exact p1 | exact congrArg ok p2) _).trans ?_
        refine (Straight.pass targets.2 _).trans ?_
        refine (Straight.pass visit_last _).trans ?_
        refine (Straight.pass (x := false) rfl _).trans ?_
        refine (Straight.pass rfl _).trans ?_
        refine (Straight.pass targets.2 _).trans ?_
        exact (Straight.pass waits_ _).trans rfl
      · show loop _ _ = _
        rw [unroll_loop]
        refine (Straight.pass (x := ControlFlow.done (scanned u near_visit d, restore (restore' ⟨⟨c, 1⟩, 1#usize⟩ none) (some (0#usize, next)))) ?_ _).trans rfl
        unfold bald_resolve_extract_drain.wait_for_next_visits_loop.body
        exact (Straight.pass stop _).trans rfl
    · rfl
  obtain ⟨q', run⟩ := run
  obtain ⟨rows, each, eq', -⟩ := ScanWait.waits_exact (σ := Unit) members () _ _ _ run
  refine ⟨q', u, run, ?_, held⟩
  rw [eq, order_] at each
  cases each with
  | @cons _ r _ rest hr nil_ =>
  cases nil_
  obtain ⟨_, _, same, _⟩ := moved_last (j := 1#usize) rfl (show next.member = some (mem 4#u32) from rfl) hr
  rw [eq', eq]
  show [ask] ++ [r.1] = _
  rw [same]; rfl
#print axioms moves_one
end PairWitness
