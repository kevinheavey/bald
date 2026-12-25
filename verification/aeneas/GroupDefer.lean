import GroupLoops

/-! `allows`: `GroupPasses` reads the named files up to its visit, and answers whether GNU ld makes the visit. As long as no group is
read again, the notes wait: `pending` is what is to be replayed, and `Tells` says what the notes are once it is. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_group_passes
open bald_resolve_extract_pipeline.bald_resolve_group_growing
namespace GroupNotes
open GroupTrack (Notes)
open LoopWalk
open bald_resolve_extract_pipeline.bald_resolve_scan_order (Visit)
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Late := Std.Usize × Visit × Slice Std.U8 × deferred.Replayed

/-- The symbols of members, each behind the named files that were read before it. -/
def pending (E : alloc.vec.Vec Eager) : Nat → List Late → Nat → List Rec
  | r, [], f => part E r f
  | r, e :: es, f => part E r e.1.val ++ e.2 :: pending E e.1.val es f

/-- The bounds go up. -/
def Rising : Nat → List Late → Nat → Prop
  | r, [], f => r ≤ f
  | r, e :: es, f => r ≤ e.1.val ∧ Rising e.1.val es f

theorem Rising.le {es : List Late} : ∀ {r f}, Rising r es f → r ≤ f := by
  induction es with
  | nil => exact id
  | cons e es ih => exact fun h => Nat.le_trans h.1 (ih h.2)
theorem Rising.more {es : List Late} {f'} : ∀ {r f}, Rising r es f → f ≤ f' → Rising r es f' := by
  induction es with
  | nil => exact Nat.le_trans
  | cons e es ih => exact fun h l => ⟨h.1, ih h.2 l⟩
theorem Rising.add {es : List Late} {e : Late} : ∀ {r}, Rising r es e.1.val → Rising r (es ++ [e]) e.1.val := by
  induction es with
  | nil => exact fun h => ⟨h, Nat.le_refl _⟩
  | cons x es ih => exact fun h => ⟨h.1, ih h.2⟩

theorem pending_more {E : alloc.vec.Vec Eager} {es : List Late} {f'} : ∀ {r f}, Rising r es f → f ≤ f' → pending E r es f' = pending E r es f ++ part E f f' := by
  induction es with
  | nil => exact fun h l => (part_join E h l).symm
  | cons e es ih => intro r f h l; simp only [pending, ih h.2 l, List.append_assoc, List.cons_append]
theorem pending_add {E : alloc.vec.Vec Eager} {es : List Late} {e : Late} : ∀ {r}, Rising r es e.1.val → pending E r (es ++ [e]) e.1.val = pending E r es e.1.val ++ [e.2] := by
  induction es with
  | nil => intro r h; simp [pending, part_none]
  | cons x es ih => intro r h; simp only [pending, List.cons_append, ih h.2, List.append_assoc]

theorem runs_append {num : List Std.U8 → Nat} {a b : List Rec} : ∀ {s t u}, Runs num a s t → Runs num b t u → Runs num (a ++ b) s u := by
  induction a with
  | nil => intro s t u h k; cases h; exact k
  | cons r a ih => intro s t u h k; cases h with | cons e h => exact .cons e (ih h k)

/-- Replaying doesn't depend on what is read so far. -/
theorem replays_at {rs : List Rec} {g g' : GroupPasses} (run : replays (σ := σ) rs g = ok g') (i : Std.Usize) : replays (σ := σ) rs { g with read := i } = ok { g' with read := i } := by
  have h := replays_put (σ := σ) rs g.eager i g.deferred g
  obtain ⟨a, b, c⟩ := replays_same run
  rw [run, Straight.pass rfl, ← a, ← c] at h
  rw [a, c] at h
  exact h.trans (congrArg ok (by simp only [put, ← a, ← c]))

/-- **What waits is replayed in its order.** -/
theorem rescan_exact {E : alloc.vec.Vec Eager} {f : Std.Usize} (l : f.val ≤ E.val.length) : ∀ (es : List Late) {it : alloc.vec.into_iter.IntoIter Late} {g g' : GroupPasses}, it.val = es → g.eager = E → Rising g.read.val es f.val →
    replays (σ := σ) (pending E g.read.val es f.val) g = ok g' →
    ∃ g1, deferred.GroupPasses.defer_until_rescan_loop it g.flags g.eager g.read g.changed g.deferred = ok (g1.flags, g1.eager, g1.read, g1.changed, g1.deferred) ∧ deferred.GroupPasses.consume_eager g1 f = ok { g' with read := f } := by
  intro es
  induction es with
  | nil =>
    intro it g g' ei ee up run
    refine ⟨g, ?_, consume_exact l ee up run⟩
    unfold deferred.GroupPasses.defer_until_rescan_loop
    rw [unroll]
    refine (Straight.pass (x := .done (g.flags, g.eager, g.read, g.changed, g.deferred)) ?_ _).trans rfl
    refine (Straight.pass (x := (none, it)) ?_ _).trans rfl
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · rfl
    · rename_i h; exact absurd (h.symm.trans ei) (by simp)
  | cons e es ih =>
    intro it g g' ei ee up run
    obtain ⟨iter, next, rest⟩ : ∃ iter, alloc.vec.into_iter.IteratorIntoIter.next it = ok (some e, iter) ∧ iter.val = es := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rename_i h; exact absurd (h.symm.trans ei) (by simp)
      · rename_i h
        have h := h.symm.trans ei
        injection h with h1 h2
        subst h1; exact ⟨_, rfl, by rw [← h2]; simp⟩
    rw [pending, replays_append] at run
    obtain ⟨a, run1, run⟩ := ParseRun.bind_ok.mp run
    obtain ⟨b, run2, run3⟩ := ParseRun.bind_ok.mp run
    have eaten := consume_exact (by have := up.2.le; omega) ee up.1 run1
    have one := replays_at (rs := [e.2]) (g := a) (g' := b) ((Straight.pass run2 _).trans rfl) e.1
    obtain ⟨b', event, eb⟩ := ParseRun.bind_ok.mp one
    cases ParseRun.same eb
    obtain ⟨a1, -, -⟩ := replays_same run1
    obtain ⟨b1, -, -⟩ := event_same run2
    obtain ⟨g1, loop_, last⟩ := ih (it := iter) (g := { b with read := e.1 }) rest (b1.trans (a1.trans ee)) up.2 (replays_at run3 e.1)
    refine ⟨g1, ?_, last⟩
    unfold deferred.GroupPasses.defer_until_rescan_loop at loop_ ⊢
    rw [unroll]
    refine (Straight.pass (x := .cont (iter, b.flags, b.eager, e.1, b.changed, b.deferred)) ?_ _).trans ?_
    swap; · exact loop_
    refine (Straight.pass next _).trans ?_
    refine (Straight.pass eaten _).trans ?_
    exact (Straight.pass event _).trans rfl
#print axioms rescan_exact

/-! ### How far the named files are read -/
/-- The symbols of named files are in the order of their visits. -/
def Ordered (E : alloc.vec.Vec Eager) : Prop := E.val.Pairwise fun a b => place a.1 ≤ place b.1
/-- So many symbols belong to named files up to this visit. -/
def cut (E : alloc.vec.Vec Eager) (v : Visit) : Nat := (E.val.takeWhile fun e => decide (place e.1 ≤ place v)).length

theorem cut_iff {E : alloc.vec.Vec Eager} (o : Ordered E) (v : Visit) (i : Nat) (h : i < E.val.length) : place (E.val[i]).1 ≤ place v ↔ i < cut E v := by
  unfold Ordered at o
  unfold cut
  generalize E.val = l at o h
  induction l generalizing i with
  | nil => simp at h
  | cons e l ih =>
    rw [List.pairwise_cons] at o
    by_cases c : place e.1 ≤ place v
    · rw [List.takeWhile_cons_of_pos (by simpa using c)]
      cases i with
      | zero => simp [c]
      | succ i =>
        have := ih i o.2 (Nat.lt_of_succ_lt_succ h)
        rw [List.length_cons, Nat.succ_lt_succ_iff]; exact this
    · rw [List.takeWhile_cons_of_neg (by simpa using c)]
      cases i with
      | zero => simp [c]
      | succ i =>
        have := o.1 (l[i]'(Nat.lt_of_succ_lt_succ h)) (List.getElem_mem _)
        simp only [List.getElem_cons_succ, List.length_nil, Nat.not_lt_zero, iff_false]; omega

theorem cut_le (E : alloc.vec.Vec Eager) (v : Visit) : cut E v ≤ E.val.length := (List.takeWhile_sublist _).length_le

theorem upto {E : alloc.vec.Vec Eager} (o : Ordered E) (v : Visit) (f : Nat) : Upto E v f (max f (cut E v)) :=
  ⟨fun k h _ l => (cut_iff o v k h).mpr (by omega), fun h => Nat.lt_of_not_le fun x => by have := (cut_iff o v _ h).mp x; omega⟩

/-- `defer_until_rescan` finds how far the named files are read. `sum` adds, with the overflow check or without. -/
theorem bound_exact {E : alloc.vec.Vec Eager} (o : Ordered E) (v : Visit) {f : Std.Usize} (l : f.val ≤ E.val.length) {β : Type} (k : Std.Usize → Result β) (sum : Std.Usize → Std.Usize → Result Std.Usize)
    (plus : ∀ a b : Std.Usize, a.val + b.val ≤ Std.Usize.max → ∃ z, sum a b = ok z ∧ z.val = a.val + b.val) :
    ∃ f' : Std.Usize, f'.val = max f.val (cut E v) ∧ (do
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Eager) E.deref f
      let b ← core.option.Option.is_some_and deferred.GroupPasses.defer_until_rescan.closure.Insts.CoreOpsFunctionFnOnceTupleShared1TupleVisitEagerNameEventBool o v
      let i ← if b then do
          let o1 ← core.slice.Slice.last E.deref
          let b1 ← core.option.Option.is_some_and deferred.GroupPasses.defer_until_rescan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1TupleVisitEagerNameEventBool o1 v
          if b1 then ok (alloc.vec.Vec.len E)
          else do
            let s2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Eager) E { start := f }
            let i1 ← core.slice.Slice.partition_point deferred.GroupPasses.defer_until_rescan.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3TupleVisitEagerNameEventBool s2 v
            sum f i1
        else ok f
      k i) = k f' := by
  have small := cut_le E v
  have room : E.val.length ≤ Std.Usize.max := E.slice.property
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Eager) E.deref f = ok E.val[f.val]? := congrArg ok (by simp [alloc.vec.Vec.deref])
  by_cases h : f.val < cut E v
  · have hf : f.val < E.val.length := by omega
    have b1 : core.option.Option.is_some_and deferred.GroupPasses.defer_until_rescan.closure.Insts.CoreOpsFunctionFnOnceTupleShared1TupleVisitEagerNameEventBool E.val[f.val]? v = ok true := by
      rw [List.getElem?_eq_getElem hf]
      exact (le_exact _ _).trans (congrArg ok (decide_eq_true ((cut_iff o v _ hf).mpr h)))
    have last : core.slice.Slice.last E.deref = ok E.val[E.val.length - 1]? := congrArg ok (by simp [alloc.vec.Vec.deref, List.getLast?_eq_getElem?])
    have hl : E.val.length - 1 < E.val.length := by omega
    have b2 : core.option.Option.is_some_and deferred.GroupPasses.defer_until_rescan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1TupleVisitEagerNameEventBool E.val[E.val.length - 1]? v = ok (decide (E.val.length - 1 < cut E v)) := by
      rw [List.getElem?_eq_getElem hl]
      exact (le_exact _ _).trans (congrArg ok (decide_eq_decide.mpr (cut_iff o v _ hl)))
    by_cases whole : E.val.length - 1 < cut E v
    · refine ⟨alloc.vec.Vec.len E, by show E.val.length = _; omega, ?_⟩
      refine (Straight.pass get _).trans ((Straight.pass b1 _).trans ((Straight.pass (x := alloc.vec.Vec.len E) ?_ _).trans rfl))
      refine (ite_eq_left rfl).trans ((Straight.pass last _).trans ((Straight.pass b2 _).trans (ite_eq_left (decide_eq_true whole))))
    · obtain ⟨s2, cut_, vs, -⟩ := Straight.result (alloc.vec.Vec.index_RangeFrom_spec E { start := f } l)
      have vs : s2.val = E.val.drop f.val := vs
      obtain ⟨i1, find, vi⟩ := Straight.result (core.slice.Slice.partition_point.spec deferred.GroupPasses.defer_until_rescan.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3TupleVisitEagerNameEventBool s2 v
        (cut E v - f.val) (by rw [vs, List.length_drop]; omega) (fun i hi => by
          have hi' : f.val + i < E.val.length := by rw [vs, List.length_drop] at hi; omega
          have e : s2.val[i] = E.val[f.val + i] := by simp only [vs, List.getElem_drop]
          rw [e]
          refine (Straight.pass (le_exact _ _) _).trans ?_
          refine congrArg (fun b => ok (b, v)) (decide_eq_decide.mpr ((cut_iff o v _ hi').trans ?_))
          omega))
      obtain ⟨f', add, vf⟩ := plus f i1 (by omega)
      refine ⟨f', by omega, ?_⟩
      refine (Straight.pass get _).trans ((Straight.pass b1 _).trans ((Straight.pass (x := f') ?_ _).trans rfl))
      refine (ite_eq_left rfl).trans ((Straight.pass last _).trans ((Straight.pass b2 _).trans ((ite_eq_right (by simp only [decide_eq_true_eq]; exact whole)).trans ?_)))
      exact (Straight.pass cut_ _).trans ((Straight.pass find _).trans add)
  · refine ⟨f, by omega, ?_⟩
    have b1 : core.option.Option.is_some_and deferred.GroupPasses.defer_until_rescan.closure.Insts.CoreOpsFunctionFnOnceTupleShared1TupleVisitEagerNameEventBool E.val[f.val]? v = ok false := by
      by_cases hf : f.val < E.val.length
      · rw [List.getElem?_eq_getElem hf]
        exact (le_exact _ _).trans (congrArg ok (decide_eq_false fun x => h ((cut_iff o v _ hf).mp x)))
      · rw [List.getElem?_eq_none (by omega)]; rfl
    refine (Straight.pass get _).trans ((Straight.pass b1 _).trans ((Straight.pass (x := f) ?_ _).trans rfl))
    exact ite_eq_right (by simp)
#print axioms bound_exact

/-- What `defer_until_rescan` does once it knows how far the named files are read. -/
def bounded (g : GroupPasses) (d : deferred.Deferred) (v : Visit) (sum : Std.Usize → Std.Usize → Result Std.Usize) (i : Std.Usize) : Result (Bool × GroupPasses) := do
  let (_, i1) ← bald_resolve_scan_order.Visit.group_pass v
  if i1 = 0#u32 then ok (true, { g with deferred := (some { d with frontier := i }) })
  else
    let (o1, o2) := core.option.Option.take (some { d with frontier := i })
    let deferred1 ← core.option.Option.unwrap o1
    let i2 := alloc.vec.Vec.len deferred1.events
    let i3 ← sum deferred1.frontier i2
    let hm ← std.collections.hash.map.HashMap.reserve (alloc.borrow.Cow.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8) (Slice.Insts.AllocBorrowToOwnedVec (σ := σ) core.clone.CloneU8))
      (alloc.borrow.Cow.Insts.CoreHashHash (σ := σ) (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash) (Slice.Insts.AllocBorrowToOwnedVec core.clone.CloneU8))
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher g.flags i3
    let iter ← alloc.vec.IntoIteratorVec.into_iter deferred1.events
    let (hm1, v, i4, hs, o3) ← deferred.GroupPasses.defer_until_rescan_loop iter hm g.eager g.read g.changed o2
    let self1 ← deferred.GroupPasses.consume_eager { flags := hm1, eager := v, read := i4, changed := hs, deferred := o3 } deferred1.frontier
    ok (false, self1)

theorem defer_bounded {g : GroupPasses} {d : deferred.Deferred} (o : Ordered g.eager) (hd : g.deferred = some d) (small : d.frontier.val ≤ g.eager.val.length) (v : Visit) :
    ∃ sum, ∃ f' : Std.Usize, f'.val = max d.frontier.val (cut g.eager v) ∧ deferred.GroupPasses.defer_until_rescan (σ := σ) g v = bounded (σ := σ) g d v sum f' := by
  unfold deferred.GroupPasses.defer_until_rescan
  rw [hd]
  first
    | obtain ⟨f', vf, eq⟩ := bound_exact o v small (bounded (σ := σ) g d v fun a b => a + b) (fun a b => a + b) fun a b h => by obtain ⟨z, h1, _, h2⟩ := Straight.plusSize a b h; exact ⟨z, h1, h2⟩
      exact ⟨fun a b => a + b, f', vf, eq⟩
    | obtain ⟨f', vf, eq⟩ := bound_exact o v small (bounded (σ := σ) g d v fun a b => ok (Std.Usize.wrapping_add a b)) (fun a b => ok (Std.Usize.wrapping_add a b)) fun a b h => by obtain ⟨z, _, h1, h2⟩ := Straight.plusSize a b h; exact ⟨z, congrArg ok h1, h2⟩
      exact ⟨fun a b => ok (Std.Usize.wrapping_add a b), f', vf, eq⟩

/-! ### The answer -/
/-- `g` has the notes `s`, once what waits is replayed. It has read the symbols of named files up to the `f`th. -/
structure Tells (num : List Std.U8 → Nat) (E : alloc.vec.Vec Eager) (g : GroupPasses) (s : Notes) (f : Nat) : Prop where
  eager : g.eager = E
  small : f ≤ E.val.length
  notes : match g.deferred with
    | none => g.read.val = f ∧ Holds num g s
    | some d => d.frontier.val = f ∧ Rising g.read.val d.events.val f ∧ ∃ g1, replays (σ := σ) (pending E g.read.val d.events.val f) g = ok g1 ∧ Holds num g1 s

/-- The notes of `g` don't depend on what waits. -/
theorem replays_wait {rs : List Rec} {g g' : GroupPasses} (run : replays (σ := σ) rs g = ok g') (d : Option deferred.Deferred) : replays (σ := σ) rs { g with deferred := d } = ok { g' with deferred := d } := by
  have h := replays_put (σ := σ) rs g.eager g.read d g
  obtain ⟨a, b, c⟩ := replays_same run
  rw [run, Straight.pass rfl] at h
  exact h.trans (congrArg ok (by simp only [put, ← a, ← b]))

variable {num : List Std.U8 → Nat}

/-- `defer_until_rescan` answers only for a first pass. Before a later pass it replays what waits. -/
theorem defer_exact (inj : ∀ a b, num a = num b → a = b) {E : alloc.vec.Vec Eager} (o : Ordered E) {g g' : GroupPasses} {s : Notes} {f : Nat} {v : Visit} {b : Bool} (h : Tells (σ := σ) num E g s f) (run : deferred.GroupPasses.defer_until_rescan (σ := σ) g v = ok (b, g')) :
    ∃ s' f', f ≤ f' ∧ f' ≤ max f (cut E v) ∧ Runs num (part E f f') s s' ∧ Tells (σ := σ) num E g' s' f' ∧ (b = true → v.pass.val = 0 ∧ f' = max f (cut E v)) ∧ (b = false → g'.deferred = none) := by
  obtain ⟨ee, small, notes⟩ := h
  cases hd : g.deferred with
  | none =>
    unfold deferred.GroupPasses.defer_until_rescan at run
    rw [hd] at notes run
    cases ParseRun.same run
    refine ⟨s, f, Nat.le_refl _, by omega, ?_, ⟨ee, small, by rw [hd]; exact notes⟩, by simp, fun _ => hd⟩
    rw [part_none E (Nat.le_refl _)]; exact .nil
  | some d =>
    rw [hd] at notes
    obtain ⟨rfl, up, g1, again, holds⟩ := notes
    subst ee
    obtain ⟨_, f', vf, eq⟩ := defer_bounded (σ := σ) o hd small v
    have run := eq.symm.trans run
    have cl := cut_le g.eager v
    have run := (Straight.pass (x := (v.rank, v.pass)) rfl _).symm.trans run
    -- The new symbols of named files follow all that waits.
    obtain ⟨g2, s', new, same2, runs, holds'⟩ := (replays_exact (σ := σ) inj (part g.eager d.frontier.val f'.val) holds)
    have up' := up.more (show d.frontier.val ≤ f'.val by omega)
    have all : replays (σ := σ) (pending g.eager g.read.val d.events.val f'.val) g = ok g2 := by
      rw [pending_more up (by omega), replays_append, Straight.pass again]; exact new
    refine ⟨s', f'.val, by omega, by omega, runs, ?_⟩
    by_cases first : v.pass = 0#u32
    · cases ParseRun.same ((ite_eq_left first).symm.trans run)
      exact ⟨⟨rfl, by omega, rfl, up', _, replays_wait all _, holds'⟩, fun _ => ⟨by rw [first]; rfl, vf⟩, by simp⟩
    · have run := (ite_eq_right first).symm.trans run
      have run := (Straight.pass (x := { d with frontier := f' }) rfl _).symm.trans run
      obtain ⟨i3, -, run⟩ := ParseRun.bind_ok.mp run
      have run := (Straight.pass (x := g.flags) rfl _).symm.trans run
      have run := (Straight.pass (x := d.events) rfl _).symm.trans run
      obtain ⟨g3, loop_, last⟩ := rescan_exact (σ := σ) (f := f') (show f'.val ≤ g.eager.val.length by omega) d.events.val (it := d.events) (g := { g with deferred := none }) rfl rfl up' (replays_wait all none)
      have run := (Straight.pass loop_ _).symm.trans run
      have run := (Straight.pass last _).symm.trans run
      cases ParseRun.same run
      exact ⟨⟨(replays_same all).1, by omega, rfl, holds'⟩, by simp, fun _ => rfl⟩
#print axioms defer_exact

theorem contains_exact (c : Changed) (x : Std.U32 × Std.U32) :
    ∃ b, std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket (Std.U32 × Std.U32)) (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) c x = ok b ∧ (b = true ↔ x ∈ c.keys) := by
  refine ⟨_, std.collections.hash.set.HashSet.contains.spec _ _ c x id (fun _ _ => rfl) (fun y => pair_eq y _), (@decide_eq_true_iff _ (_)).trans ?_⟩
  rw [List.map_id]

/-- **`allows` reads the named files up to its visit, and tells whether GNU ld makes it**: it is in the first pass, or the pass before
added a name to the list of undefined names. -/
theorem allows_exact (inj : ∀ a b, num a = num b → a = b) {E : alloc.vec.Vec Eager} (o : Ordered E) {g g' : GroupPasses} {s : Notes} {f : Nat} {v : Visit} {b : Bool} (h : Tells (σ := σ) num E g s f) (run : g.allows (σ := σ) v = ok (b, g')) :
    ∃ s', Runs num (part E f (max f (cut E v))) s s' ∧ Tells (σ := σ) num E g' s' (max f (cut E v)) ∧ (b = true ↔ v.pass.val = 0 ∨ s'.grew v.rank.val (v.pass.val - 1)) := by
  unfold GroupPasses.allows at run
  obtain ⟨⟨b1, g1⟩, first, run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨s1, f1, l1, l2, runs1, tells, yes, no⟩ := defer_exact inj o h first
  cases b1 with
  | true =>
    cases ParseRun.same run
    obtain ⟨z, e⟩ := yes rfl
    subst e
    exact ⟨s1, runs1, tells, by simp [z]⟩
  | false =>
    obtain ⟨ee, small, notes⟩ := tells
    have none_ := no rfl
    rw [none_] at notes
    obtain ⟨rfl, holds⟩ := notes
    have cl := cut_le E v
    have room : E.val.length ≤ Std.Usize.max := E.slice.property
    obtain ⟨F, vF⟩ : ∃ F : Std.Usize, F.val = max g1.read.val (cut E v) := ⟨Usize.ofNatCore (max g1.read.val (cut E v)) (by scalar_tac), by simp⟩
    have eF : F.val = max f (cut E v) := by omega
    obtain ⟨g2, s', new, -, runs, holds'⟩ := replays_exact (σ := σ) inj (part E g1.read.val F.val) holds
    have loop_ := allows_loop_exact (σ := σ) (by omega) _ rfl ee (by omega) (vF ▸ upto o v g1.read.val) new
    have run := (Straight.pass loop_ _).symm.trans run
    have run := (Straight.pass (x := (v.rank, v.pass)) rfl _).symm.trans run
    obtain ⟨a2, -, c2⟩ := replays_same new
    have tells' : Tells (σ := σ) num E { g2 with read := F } s' F.val := ⟨a2.trans ee, by omega, by simp only [c2, none_]; exact ⟨trivial, holds'⟩⟩
    refine ⟨s', ?_, ?_⟩
    · rw [← eF, ← part_join E l1 (by omega)]; exact runs_append runs1 runs
    rw [← eF]
    by_cases z : v.pass = 0#u32
    · cases ParseRun.same ((ite_eq_left z).symm.trans run)
      exact ⟨tells', by simp [z]⟩
    · have run := (ite_eq_right z).symm.trans run
      obtain ⟨i, sub_, run⟩ := ParseRun.bind_ok.mp run
      have pos : v.pass.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
      obtain ⟨i', sub', wrap, vi⟩ := Straight.minus32 v.pass 1#u32 (by have : (1#u32 : Std.U32).val = 1 := rfl; omega)
      obtain rfl : i = i' := by first | exact ParseRun.same (sub_.symm.trans sub') | exact (ParseRun.same sub_).symm.trans wrap
      have vi : i.val = v.pass.val - 1 := vi
      obtain ⟨_, look_, is⟩ := contains_exact g2.changed (v.rank, i)
      have run := (Straight.pass look_ _).symm.trans run
      cases ParseRun.same run
      refine ⟨tells', is.trans ?_⟩
      rw [holds'.grew, vi]
      simp [pos]
#print axioms allows_exact
end GroupNotes
