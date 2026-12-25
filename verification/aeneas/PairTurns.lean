import PairMoves

/-! The two rounds of the link in `PairWitness`: what each needs, and the first turn. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_lazy_table bald_resolve_extract_pipeline.bald_resolve_lazy_providers
open LinkResolve (Object Defn Demand Served Offers Provides Shelf Place Lazy demands)
namespace PairWitness
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open DrainRun DrainStep ScanReplay AppendRows
open ProviderPick (number several label)
open ScanWitness (vec mem nameRef spelt Visit Waiting Chosen unroll_loop)

variable {g : Tracking}

theorem level_of {live : List Object} {t : LazyTable} {fl : Slice Bool} (at_ : At archives t live fl) (e : EntryRef) (k : Nat) (h : archives.entry k = some e) :
    ∃ r s, t.slots.states.val[label e - 1]?.map (fun p => (p.regular.1.val, p.shared.1.val)) = some (r, s) ∧ max r s = SeedNeeds.strongest live k :=
  (at_.bytes k { ask with entry := e } h).2

theorem levels {x y : Std.U8} {live : List Object} {fl : Slice Bool} (at_ : At archives (table x y) live fl) : SeedNeeds.strongest live 1 = x.val ∧ SeedNeeds.strongest live 2 = y.val := by
  obtain ⟨r, s, a, ha⟩ := level_of at_ one 1 rfl
  obtain ⟨u, v, b, hb⟩ := level_of at_ two 2 rfl
  simp [table, vec, label, nameRef, one, two, ScanWitness.pair] at a b
  omega

/-- The table after another member is loaded. -/
theorem raised_to {x y x' y' : Std.U8} {live : List Object} {fl fl' : Slice Bool} {i : Nat} {o : Object} (at_ : At archives (table x y) live fl) (ho : archives.member i = some o)
    (flag : fl'.val = fl.val.set i true) (h1 : x'.val = max x.val (SeedNeeds.strongest [o] 1)) (h2 : y'.val = max y.val (SeedNeeds.strongest [o] 2)) :
    At archives (table x' y') (live ++ [o]) fl' := by
  obtain ⟨a, b⟩ := levels at_
  refine { toBuilt := built _ _, bytes := fun k q h => ?_, inside := fun j p h => ?_, flag := fun j p h => ?_ }
  · rcases entries h with ⟨rfl, e⟩ | ⟨rfl, e⟩
    all_goals
      unfold SeedNeeds.Records SeedNeeds.bytes
      rw [ScanWitness.strongest_snoc, show SeedNeeds.label q = label q.entry from rfl, e]
      refine ⟨by decide, _, 0, ?_, Nat.max_eq_left (Nat.zero_le _)⟩
    · rw [a, ← h1]; simp [table, vec, label, nameRef, one, ScanWitness.pair]
    · rw [b, ← h2]; simp [table, vec, label, nameRef, two, ScanWitness.pair]
  · rw [flag, List.length_set]; exact at_.inside j p h
  · rw [flag, List.mem_append, List.getElem?_set, List.mem_singleton]
    by_cases same : i = j
    · subst same
      rw [ho] at h; cases h
      rw [ite_eq_left rfl, ite_eq_left (at_.inside i o ho)]; simp
    · have ne : p ≠ o := by
        rintro rfl
        rcases members_ ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases members_ h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
          first | exact same rfl | exact absurd e (by decide)
      rw [ite_eq_right same, at_.flag j p h]; simp [ne]

theorem apart_rows : row one [two] ≠ row two [] ∧ row one [] ≠ row two [] ∧ row one [] ≠ row one [two] := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> have e := congrArg (fun r : Row => r.2.2.val) e <;> simp [row, one, two, nameRef] at e

theorem raises : raise (table 0#u8 0#u8) (row one [two]) (table 3#u8 0#u8) ∧ raise (table 3#u8 0#u8) (row two []) (table 3#u8 3#u8) := by
  constructor
  · intro live fl fl' i o at_ ho hr hf
    rcases rows_ hr with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · rw [e] at ho hf; cases ho
      exact raised_to at_ rfl hf (by decide +kernel) (by decide +kernel)
    · exact (apart_rows.2.2 e.symm).elim
    · exact (apart_rows.1 e).elim
  · intro live fl fl' i o at_ ho hr hf
    rcases rows_ hr with ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
    · exact (apart_rows.1 e.symm).elim
    · exact (apart_rows.2.1 e.symm).elim
    · rw [e] at ho hf; cases ho
      exact raised_to at_ rfl hf (by decide +kernel) (by decide +kernel)

/-- An open reference wants its member. -/
theorem wants {t : LazyTable} {live : List Object} {fl : Slice Bool} (at_ : At archives t live fl) (q : SeedNeeds.Entry) (d : Demand) (m : MemberIndex) (j : Std.Usize)
    (entry_ : archives.entry d.ref.key = some q.entry) (ordinary : d.upgrade = false) (kind : q.upgrade_common = false) (visible : q.local = false) (mine : q.member = some m) (ej : j.val = number m)
    (open_ : q.blocked = false ∧ q.after_provider = false ∧ q.expression = false) (off : fl.val[j.val]? = some false) : q.wanted t fl = ok (some j) := by
  obtain ⟨res, run, some_, none_⟩ := DrainChoice.wanted_exact (at_.bytes _ q entry_) at_.plain ordinary kind (.inl visible) mine fl
    (by rw [← ej]; exact (List.getElem?_eq_some_iff.mp off).1)
  rcases some_ with rfl | ⟨i, rfl, ei⟩
  · rcases none_.mp rfl with (h | ⟨h | h, -⟩) | h
    · rw [open_.1] at h; cases h
    · rw [open_.2.1] at h; cases h
    · rw [open_.2.2] at h; cases h
    · rw [← ej, off] at h; cases h
  · rw [run, show i = j from UScalar.eq_of_val_eq (ei.trans ej.symm)]

theorem pops {u : Waiting} {x : ScanTurn.Spot} (h : ScanTurn.Held order u [x]) (i : Std.Usize) (at_ : x.position = i.val) :
    ∃ w, u.pop = ok (some (x.visit, x.sweep, i), w) ∧ ScanTurn.Held order w [] ∧ w.buckets.val.length = u.buckets.val.length := by
  obtain ⟨y, rest, i', w, run, here, split_, held, _, _, len⟩ := (ScanTurn.turn_exact seat.placed h).2 (by simp)
  have one := split_.length_eq
  cases rest with
  | cons y ys => simp at one
  | nil =>
    have : y = x := by simpa using (split_.mem_iff.mpr List.mem_cons_self)
    subst this
    have : i' = i := UScalar.eq_of_val_eq (here.trans at_)
    subst this
    exact ⟨w, run, held, len⟩

/-- The turn of the reference: the first visit of input 1 after the named file. -/
theorem first_turn {w : Waiting} (good : ScanQueue.Good w) (none_ : ScanQueue.waits w = []) (small : w.buckets.val.length = 0) :
    ∃ u, bald_resolve_extract_drain.wait_for_first_visits (table 0#u8 0#u8) (chosen g) (vec [ask]).deref causes.deref (flags false false false) (scan w) 0#usize = ok (scan u) ∧
      ScanTurn.Held order u [turn] ∧ u.buckets.val.length ≤ 1 := by
  have positive : 0 < Usize.max := by scalar_tac
  obtain ⟨u, push, good', perm, few⟩ := ScanQueue.push_exact w good near_visit 0#u32 1#usize 0#usize (by decide) (by decide)
    (by rw [none_]; exact positive) (.inl (by rw [small]; exact positive))
  refine ⟨u, ?_, ⟨good', by rw [none_] at perm; exact perm, fun x hx => ?_⟩, by omega⟩
  rotate_left
  · cases List.mem_singleton.mp hx
    exact ⟨by decide, by decide, by rw [length_.1]; decide, (ranks 1 (by decide)).symm, first.2.1.symm⟩
  have own : (vec [ask]).deref.val = [ask] := by simp [vec, alloc.vec.Vec.deref]
  obtain ⟨s, cut, es⟩ : ∃ s : Slice SeedNeeds.Entry, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice SeedNeeds.Entry)
      (vec [ask]).deref { start := 0#usize } = ok s ∧ s.val = [ask] := by
    simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index, own]
  have next0 : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter SeedNeeds.Entry)
      ⟨⟨s, 0⟩, 0#usize⟩ = ok (some (0#usize, ask), ⟨⟨s, 1⟩, 1#usize⟩) := by
    obtain ⟨n, add, -, en⟩ := Straight.plusSize 0#usize 1#usize (by show 0 + 1 ≤ _; omega)
    have en : n = 1#usize := UScalar.eq_of_val_eq en
    subst en
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
    refine (Straight.pass (x := (some ask, ⟨s, 1⟩)) ((ScanWitness.item_next s 0).trans (by rw [es]; rfl)) _).trans ?_
    exact (Straight.pass add _).trans rfl
  have next1 : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter SeedNeeds.Entry)
      ⟨⟨s, 1⟩, 1#usize⟩ = ok (none, ⟨⟨s, 1⟩, 1#usize⟩) := by
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
    exact (Straight.pass (x := (none, ⟨s, 1⟩)) ((ScanWitness.item_next s 1).trans (by rw [es]; rfl)) _).trans rfl
  have visit_ : (table 0#u8 0#u8).order.next_visit 1#usize ⟨4#u32, 0#u32, 0#u32⟩ = ok near_visit := by
    have r : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) order.rank 1#usize = ok 4#u32 := by
      rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, order, vec]
    have a : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) order.start 1#usize = ok 1#u32 := by
      rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, order, vec]
    unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.next_visit
    refine (Straight.pass r _).trans ((Straight.pass a _).trans ?_)
    refine (Straight.pass (x := Ordering.eq) (by rfl) _).trans ?_
    refine (Straight.pass (x := 0#u32) (by rfl) _).trans ?_
    obtain ⟨z, p1, p2, ez⟩ := Straight.plus32 0#u32 0#u32 (by decide)
    have ez : z = 0#u32 := UScalar.eq_of_val_eq ez
    subst ez
    exact (Straight.pass (x := 0#u32) (by first | exact p1 | exact congrArg ok p2) _).trans rfl
  have waits_ : bald_resolve_extract_drain.wait (σ := Unit) w () (flags false false false) (near_visit, 0#u32) 1#usize 0#usize = ok (u, ()) := by
    unfold bald_resolve_extract_drain.wait
    refine (Straight.pass (x := false) ?_ _).trans ?_
    · simp [Slice.index_usize, flags]
    · exact (Straight.pass push _).trans rfl
  unfold bald_resolve_extract_drain.wait_for_first_visits
  refine (Straight.pass cut _).trans ?_
  refine (Straight.pass (x := (⟨s, 0⟩ : core.slice.iter.Iter SeedNeeds.Entry)) rfl _).trans ?_
  refine (Straight.pass (x := (⟨⟨s, 0⟩, 0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter SeedNeeds.Entry))) rfl _).trans ?_
  unfold bald_resolve_extract_drain.wait_for_first_visits_loop
  rw [unroll_loop]
  refine (Straight.pass (x := ControlFlow.cont ((⟨⟨s, 1⟩, 1#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter SeedNeeds.Entry)), scan u)) ?_ _).trans ?_
  · unfold bald_resolve_extract_drain.wait_for_first_visits_loop.body
    refine (Straight.pass next0 _).trans ?_
    obtain ⟨z, p1, p2, ez⟩ := Straight.plusSize 0#usize 0#usize (by decide)
    have ez : z = 0#usize := UScalar.eq_of_val_eq ez
    subst ez
    refine (Straight.pass (x := 0#usize) (by first | exact p1 | exact congrArg ok p2) _).trans ?_
    have cause : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice ((Slice Std.U8) × bald_resolve_extract_types.WhyReferrer))
        causes.deref 0#usize = ok (some (spelt, .File 0#u32)) := by
      simp [causes, vec, alloc.vec.Vec.deref, core.slice.Slice.get]
    refine (Straight.pass cause _).trans ?_
    refine (Straight.pass (x := none) ?_ _).trans ?_
    · show bald_resolve_map_walk.MapWalk.script_source (chosen g).map_walk _ _ = _
      exact (Straight.pass (x := none) rfl _).trans rfl
    refine (Straight.pass (x := ⟨4#u32, 0#u32, 0#u32⟩) ?_ _).trans ?_
    · unfold core.option.Option.unwrap_or_else
      dsimp only
      unfold bald_resolve_extract_drain.wait_for_first_visits.closure_1.Insts.CoreOpsFunctionFnOnceTupleVisit.call_once
      refine (Straight.pass cause _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      refine (Straight.pass (x := 0#usize) rfl _).trans ?_
      simp [Slice.index_usize, vec, alloc.vec.Vec.deref]
    refine (Straight.pass targets.1 _).trans ?_
    refine (Straight.pass (x := order) rfl _).trans ?_
    refine (Straight.pass visit_ _).trans ?_
    exact (Straight.pass waits_ _).trans rfl
  · show loop _ _ = _
    rw [unroll_loop]
    refine (Straight.pass (x := ControlFlow.done (scan u)) ?_ _).trans rfl
    unfold bald_resolve_extract_drain.wait_for_first_visits_loop.body
    exact (Straight.pass next1 _).trans rfl
end PairWitness
