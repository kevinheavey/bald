import PairTurns

/-! Every assumption of `scan_loads` holds for the link in `PairWitness`, and it says that inputs 1 and 3 are loaded. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_lazy_table bald_resolve_extract_pipeline.bald_resolve_lazy_providers
open LinkResolve (Object Defn Demand Served Offers Provides Shelf Place Lazy demands)
namespace PairWitness
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open DrainRun DrainStep ScanReplay AppendRows ScanStart
open ProviderPick (number several label)
open ScanWitness (vec mem nameRef spelt Visit Waiting Chosen unroll_loop)

variable {g : Tracking}

theorem ahead (a b : Visit) (h : a.archive ≠ b.archive) :
    core.cmp.PartialEq.ne.trait_default bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialEqVisit a b = ok true := by
  have : bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialEqVisit.eq a b = ok false := by
    unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialEqVisit.eq
    simp [h]
  exact (Straight.pass this _).trans rfl

/-- The loop loads input 1, then input 3, and then nothing waits. -/
theorem loop_ends {G : Nat → Tracking → Prop} (follows : Follows G) (hg : G 0 g) {u : Waiting} (h : ScanTurn.Held order u [turn]) (few : u.buckets.val.length ≤ 1) :
    ∃ s' z, Rounds members ScanWitness.names none () () nothing raise (table 0#u8 0#u8) (begins g u) (table 3#u8 3#u8) s' ∧ s'.scan.pending.pop = ok (none, z) := by
  have big : 2 < Usize.max := by scalar_tac
  have own : (vec [ask]).val = [ask] := by simp [vec]
  have own' : (vec [ask]).deref.val = [ask] := own
  let vs : alloc.vec.Vec Visit := vec [⟨5#u32, 0#u32, 0#u32⟩, ⟨5#u32, 0#u32, 1#u32⟩, ⟨5#u32, 0#u32, 2#u32⟩, ⟨5#u32, 0#u32, 2#u32⟩, ⟨5#u32, 0#u32, 4#u32⟩]
  have five : vs.val.length = 5 := by simp [vs, vec]
  -- What the tracker answers.
  have state_ {t : LazyTable} {live : List Object} {fl : Slice Bool} (at_ : At archives t live fl) (e : EntryRef) (k : Nat) (h : archives.entry k = some e) : ∃ s, EntryRef.definition_state e t = ok s :=
    ⟨_, (SeedNeeds.state_exact (at_.bytes k { ask with entry := e } h)).2⟩
  have states {t : LazyTable} {live : List Object} {fl : Slice Bool} (at_ : At archives t live fl) (e : EntryRef) (asks : List EntryRef) (h) (known : ∀ x ∈ e :: asks, x = one ∨ x = two) :
      ∀ x, some x ∈ (row e asks h).2.2.val → ∃ s, EntryRef.definition_state x t = ok s := by
    intro x hx
    have hx : x ∈ e :: asks := by simpa [row] using hx
    rcases known x hx with rfl | rfl
    · exact state_ at_ one 1 rfl
    · exact state_ at_ two 2 rfl
  obtain ⟨g1, allow1, hg1⟩ := follows.visit hg (v := near_visit) rfl
  -- The turn of the named file's reference.
  obtain ⟨w, pop, held, len⟩ := pops h 0#usize rfl
  have turn1 := takes_turn (table 0#u8 0#u8) rfl ⟨[]⟩ vs ⟨0#u32, 0#u32, 0#u32⟩ near_visit ⟨0#u32, 0#u32, 0#u32⟩ [] w (vec [ask]).deref causes.deref (flags false false false)
    0#usize 1#usize ask (by rw [own']; rfl) rfl names_.1.2.2.1 targets.1 (by simp [flags]) (ahead _ _ (by decide)) allow1
  obtain ⟨p1, admits1, mine⟩ := (admitted (table 0#u8 0#u8) vs near_visit).1
  let fl1 := flags true false false
  have at1 : At archives (table 3#u8 0#u8) [user, near] fl1 := raised_to starts_at (i := 1) (o := near) rfl (by simp [fl1, flags]) (by decide +kernel) (by decide +kernel)
  obtain ⟨queue1, cs1, asks1, eq1⟩ := appended at1 vs (vec [ask]) causes (by rw [own]; decide) (by simp [causes, vec])
  have eq1 : queue1.val = [ask, next] := by rw [eq1, own]; rfl
  have same : queue1.deref.val = queue1.val := by simp [alloc.vec.Vec.deref]
  have eqd := same.trans eq1
  obtain ⟨p2, d2, takes1⟩ := takes (t := table 0#u8 0#u8) (later := table 3#u8 0#u8) (q := ask) (position := 0#usize) (call.1 rfl) p1 vs near_visit (.inl ⟨rfl, rfl, mine⟩)
    (starts_in.1 1#usize rfl) (claims.1 _ _) (fl := flags false false false) (by simp [flags]) (show fl1.val = _ by simp [fl1, flags]) [0#usize, 1#usize]
    (by simp [ScanAppend.rowsOf, row, List.range, List.range.loop]) asks1 (.some rfl (.some rfl (.none rfl)))
  obtain ⟨g2, noted1, hg2⟩ := follows.member (i := 1#usize) (v := near_visit) hg1 (states at1 one [two] (by decide) (by simp)) (by simp only [row, Slice.from_val, List.length_cons, List.length_map, List.length_nil]; scalar_tac)
  obtain ⟨vs1, len1, notes1⟩ := notes (table 3#u8 0#u8) p2 vs near_visit d2 w 1#usize (call.1 rfl) (by rw [five]; decide) (reads_visit.1 1#usize rfl) (.inl rfl) noted1
  obtain ⟨g3, allow2, hg3⟩ := follows.visit hg2 (v := last_visit) rfl
  obtain ⟨q1, u1, moves1, eq1', held1⟩ := moves_one (table 3#u8 0#u8) rfl queue1.deref eqd fl1 (last_apart at1) w held (by omega) (.Sparse ⟨d2⟩)
  let mid : Kept := ⟨2#usize, state g2 p2 vs1 near_visit, queue1, cs1, fl1, scanned u1 near_visit (.Sparse ⟨d2⟩)⟩
  have round1 : Round members ScanWitness.names none () () nothing raise (table 0#u8 0#u8) (begins g u) (table 3#u8 0#u8) mid := by
    refine .load (s1 := ⟨1#usize, state g1 ⟨[]⟩ vs near_visit, vec [ask], causes, flags false false false, scanned w near_visit (.Sparse ⟨[]⟩)⟩) (q := ask) (j := 1#usize)
      (q2 := queue1.deref) (q3 := q1) ⟨⟨w, (vec [ask]).deref, (vec [ask]).deref, pop, rfl, rfl, turn1⟩, rfl, rfl, rfl⟩ (by show (vec [ask]).val[0]? = _; rw [own]; rfl)
      (wants starts_at ask ⟨user, ⟨1, false⟩, false⟩ (mem 2#u32) 1#usize rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ (by simp [flags])) admits1 takes1 ?_ notes1 same moves1
      (eq1.trans eq1'.symm) (by show 2 = queue1.val.length; rw [eq1]; rfl) rfl rfl rfl
    intro r hr
    cases AppendRows.ok_inj (hr.symm.trans (call.1 rfl)); exact raises.1
  -- The turn of the reference that input 1 has.
  obtain ⟨w2, pop2, held2, _⟩ := pops held1 1#usize rfl
  have turn2 := takes_turn (table 3#u8 0#u8) rfl p2 vs1 near_visit last_visit near_visit d2 w2 queue1.deref cs1.deref fl1
    1#usize 3#usize next (by rw [eqd]; rfl) rfl names_.2.2.2.1 targets.2 (last_apart at1) (ahead _ _ (by decide)) allow2
  let fl2 := flags true false true
  have at2 : At archives (table 3#u8 3#u8) [user, near, last] fl2 := raised_to at1 (i := 3) (o := last) rfl (by simp [fl1, fl2, flags]) (by decide +kernel) (by decide +kernel)
  obtain ⟨p3, d3, takes2⟩ := takes (t := table 3#u8 0#u8) (later := table 3#u8 3#u8) (q := next) (position := 1#usize) (call.2.2 rfl) p2 vs1 last_visit (.inr rfl)
    (starts_in.2 3#usize rfl) (claims.2 _) (fl := fl1) (by simp [fl1, flags]) (show fl2.val = _ by simp [fl1, fl2, flags]) [0#usize]
    (by simp [ScanAppend.rowsOf, row]) (fun _ => nothing_asked _ _ _ _ queue1 cs1 _) (.some rfl (.none rfl))
  obtain ⟨g4, noted2, _⟩ := follows.member (i := 3#usize) (v := last_visit) hg3 (states at2 two [] (by decide) (by simp)) (by simp only [row, Slice.from_val, List.length_cons, List.length_map, List.length_nil]; scalar_tac)
  obtain ⟨vs2, _, notes2⟩ := notes (table 3#u8 3#u8) p3 vs1 last_visit d3 w2 3#usize (call.2.2 rfl) (by rw [len1, five]; decide) (reads_visit.2 3#usize rfl) (.inr rfl) noted2
  obtain ⟨q2, moves2, eq2⟩ := moves_none (table 3#u8 3#u8) queue1.deref fl2 (scanned w2 last_visit (.Sparse ⟨d3⟩)) last_visit 0#u32 1#usize 3#usize 2#usize
    (by rw [eqd]; rfl)
  let done_ : Kept := ⟨2#usize, state g4 p3 vs2 last_visit, queue1, cs1, fl2, scanned w2 last_visit (.Sparse ⟨d3⟩)⟩
  obtain ⟨z, stop⟩ := (ScanTurn.turn_exact seat.placed held2).1 rfl
  refine ⟨done_, z, .cons round1 (.cons ?_ .nil), stop⟩
  refine .load (s1 := ⟨2#usize, state g3 p2 vs1 last_visit, queue1, cs1, fl1, scanned w2 last_visit (.Sparse ⟨[]⟩)⟩) (q := next) (j := 3#usize)
    (q2 := queue1.deref) (q3 := q2) ⟨⟨w2, queue1.deref, queue1.deref, pop2, same, same.symm, turn2⟩, rfl, rfl, rfl⟩ (by show queue1.val[1]? = _; rw [eq1]; rfl)
    (wants at1 next ⟨near, ⟨2, false⟩, false⟩ (mem 4#u32) 3#usize rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ (last_apart at1)) ((admitted (table 3#u8 0#u8) vs1 last_visit).2 p2) takes2 ?_ notes2 same moves2
    (eq2.trans same).symm (by show 2 = queue1.val.length; rw [eq1]; rfl) rfl rfl rfl
  intro r hr
  cases AppendRows.ok_inj (hr.symm.trans (call.2.2 rfl)); exact raises.2

/-- The queue at the start, with the file and the demand of its entry. -/
def slot : Slot := ⟨user, ⟨user, ⟨1, false⟩, false⟩, ask⟩

theorem links : LinkResolve.Links [] units [user, near, last, lib] :=
  .unit (.more (live := []) (.stop (by decide +kernel))) .done

theorem asked : bald_resolve_extract_queue.QueueEntry.reference_from (table 0#u8 0#u8) one 0#usize = ok ask := by
  obtain ⟨i, index, ei⟩ := ProviderPick.index_exact (mem 2#u32)
  have : i = 1#usize := UScalar.eq_of_val_eq ei
  subst this
  unfold bald_resolve_extract_queue.QueueEntry.reference_from
  refine (Straight.pass (pick_one _ _ 0#usize (by decide)) _).trans ((Straight.pass index _).trans ?_)
  have no : ¬ (0#usize > 1#usize) := by decide
  simp only [no, ite_false, decide_false]
  refine (Straight.pass (x := false) rfl _).trans ?_
  refine (Straight.pass (x := order) rfl _).trans ?_
  refine (Straight.pass (x := false) rfl _).trans ?_
  exact (Straight.pass (x := ask) rfl _).trans rfl

theorem no_provider (n : Std.Usize) : ClaimStep.got (chosen g) n = none := by
  simp [ClaimStep.got, chosen, ScanWitness.chosen]

theorem first_visits : ∃ vs, (chosen g).visits = ok (some vs) ∧ ∀ (i : Std.Usize) v p, archives.file i.val = some p → vs.val[i.val]? = some v →
    ScanVisits.To archives.base.order v i.val ∧ v.pass.val = 0 := by
  refine ⟨(vec [(⟨5#u32, 0#u32, 0#u32⟩ : Visit), ⟨5#u32, 0#u32, 1#u32⟩, ⟨5#u32, 0#u32, 2#u32⟩, ⟨5#u32, 0#u32, 2#u32⟩, ⟨5#u32, 0#u32, 4#u32⟩]).deref, ?_, fun i v p file at_ => ?_⟩
  · unfold bald_resolve_extract_chosen.Chosen.visits
    rfl
  · rcases files file with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at at_ ⊢ <;> cases at_
    · exact ⟨⟨(ranks 0 (by decide)).symm, first.1.symm⟩, rfl⟩
    · exact ⟨⟨(ranks 1 (by decide)).symm, first.2.1.symm⟩, rfl⟩
    · exact ⟨⟨(ranks 2 (by decide)).symm, first.2.2.1.symm⟩, rfl⟩
    · exact ⟨⟨(ranks 3 (by decide)).symm, first.2.2.2.1.symm⟩, rfl⟩
    · exact ⟨⟨(ranks 4 (by decide)).symm, first.2.2.2.2.symm⟩, rfl⟩

theorem table_size (n : Nat) : (wide archives [] named units place).size n = if n = 0 then 4 else 0 := by
  rcases n with - | n <;> simp [LinkResolve.Table.size, wide, units]

/-- The library is behind an archive that has the name, for both names. -/
theorem library_late {k : Nat} (known : k = 1 ∨ k = 2) (p : Object) : ¬LinkResolve.Early (wide archives [] named units place) ⟨p, ⟨k, false⟩, false⟩ := by
  rintro ⟨g, mg, ⟨x, hx, -⟩, before⟩
  rcases List.mem_cons.mp mg with rfl | mg
  · cases hx
  cases List.mem_singleton.mp mg
  have before := before.resolve_left (by simp [wide])
  rcases known with rfl | rfl
  · have := before near ((lazy_iff _).mpr (.inl rfl)) ((ScanLate.offers_ rfl).mpr ((provides 1).1.mpr rfl))
    revert this; show ¬(place lib).Lt (place near); rw [places.2.1, places.2.2.2.2]; simp [Place.Lt]
  · have := before last ((lazy_iff _).mpr (.inr (.inr rfl))) ((ScanLate.offers_ rfl).mpr ((provides 2).2.2.mpr rfl))
    revert this; show ¬(place lib).Lt (place last); rw [places.2.2.2.1, places.2.2.2.2]; simp [Place.Lt]

theorem definer_is (l : Bool) : GroupShadow.definer shadows 1 l = some (if l then core.num.Usize.MAX else 4#usize) ∧ GroupShadow.definer shadows 2 l = some (if l then core.num.Usize.MAX else 4#usize) := by
  cases l <;> simp [GroupShadow.definer, shadows, noted]

/-- The table does not have the names of the library, and `group_shadows` does. -/
theorem late {used : Object → Prop} : Late members () archives [] named [user] units place spot shadows used where
  lies := ⟨seat.placed, seat.file, (built 0#u8 0#u8).within, rfl, fun o mo _ => by
      rcases List.mem_cons.mp mo with rfl | mo
      · exact ⟨0, rfl⟩
      · cases List.mem_singleton.mp mo; exact ⟨4, rfl⟩,
    fun _ mp out _ z => (command [] (by simp)).differ mp out z⟩
  named := ⟨fun d _ _ ⟨o, ho, x, hx, _⟩ => (by cases List.mem_singleton.mp ho; cases hx), fun g h => (by cases h), fun o ho z => by
    cases List.mem_singleton.mp ho
    exact seat.apart _ z (by simp)⟩
  shades := by
    constructor
    · intro k e l i he found real
      have : i = 4#usize := by
        have top : (core.num.Usize.MAX).val = Usize.max := by simp [core.num.Usize.MAX, Usize.max_def]
        rcases entries he with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · rw [show label one = 1 from by decide, (definer_is l).1] at found
          cases l
          · exact (Option.some.inj found).symm
          · exact (real ((congrArg UScalar.val (Option.some.inj found)).symm.trans top)).elim
        · rw [show label two = 2 from by decide, (definer_is l).2] at found
          cases l
          · exact (Option.some.inj found).symm
          · exact (real ((congrArg UScalar.val (Option.some.inj found)).symm.trans top)).elim
      subst this
      refine ⟨lib, rfl, by simp, by simp, ?_⟩
      rcases entries he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨ScanWitness.define 1, by simp [lib, ScanWitness.object], rfl⟩
      · exact ⟨ScanWitness.define 2, by simp [lib, ScanWitness.object], rfl⟩
    · intro _ d e g _ _ he _ _ mg out has
      have is : lib = g := by
        rcases List.mem_cons.mp mg with rfl | mg
        · obtain ⟨x, hx, -⟩ := has; cases hx
        · exact (List.mem_singleton.mp mg).symm
      refine ⟨g, mg, out, has, .inl rfl, fun _ _ _ => ⟨4#usize, ?_, by scalar_tac, congrArg some is⟩⟩
      rcases entries he with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact (definer_is false).1
      · exact (definer_is false).2
  lanes i o r d ho hr _ hides := by
    obtain ⟨_, ⟨m, hm, -⟩, -⟩ := hides
    rcases rows_ hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [row] at hm

theorem seed : Seed archives [] named units place causes.val 0 slot where
  user := by simp [slot]
  out := by simp
  ask := by decide +kernel
  hard := rfl
  open_ := by
    constructor
    · exact library_late (.inl rfl) user
    · rintro ⟨o, ho, read_, x, hx, -⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · cases hx
      cases List.mem_singleton.mp ho
      refine absurd (read_ (by simp [wide])) (?_ : ¬LinkResolve.Here _ _ _)
      have near_ : (place (DrainRun.chosen archives user slot.demand)).unit = 0 ∧ 0 < (place (DrainRun.chosen archives user slot.demand)).shelf ∧ (place (DrainRun.chosen archives user slot.demand)).shelf < 3 := by
        obtain ⟨z, -⟩ := ScanLate.chosen_lazy seated (built _ _) (p := user) (i := 0#usize) rfl (d := slot.demand)
          ⟨near, (lazy_iff _).mpr (.inl rfl), (ScanLate.offers_ rfl).mpr ((provides 1).1.mpr rfl)⟩
        rcases (lazy_iff _).mp z with e | e | e <;> rw [e] <;> decide
      obtain ⟨unit, low, high⟩ := near_
      generalize g : place (DrainRun.chosen archives user slot.demand) = x at unit low high
      have now : (wide archives [] named units place).seed slot.user slot.demand = ⟨0, x.shelf, 0, x.row⟩ := by
        unfold LinkResolve.Table.seed
        rw [ite_eq_right (by simp [wide])]
        change (place user).time.next ((wide archives [] named units place).size (place (DrainRun.chosen archives user slot.demand)).unit) (place (DrainRun.chosen archives user slot.demand)) = _
        rw [g, unit, table_size, places.1]
        simp [LinkResolve.Due.next, Place.time, unit, show x.shelf ≠ 0 by omega, Nat.mod_eq_of_lt (show x.shelf < 4 by omega)]
      rw [now]
      rintro (h | h | ⟨-, h⟩)
      · cases h
      · change (place lib).unit < 0 at h; omega
      · change (place lib).shelf < x.shelf at h; rw [places.2.2.2.2] at h; dsimp only at h; omega
  made := ⟨0#usize, 0#u32, spelt, one, false, _, by simp [archives, slot], by simp [archives, slot], asked, rfl, .inl rfl, by simp [causes, vec], rfl⟩
  kept := fun h => by cases h

/-- **The assumptions of `scan_loads` hold together for a name that two archives have**, and for a member that asks for a name. It
says that Bald loads input 1, which comes first, and input 3, but not input 2, which also has the name of input 1. -/
theorem pair_loads : ∃ (w u : Waiting) (s' : Kept) (z : Waiting), ScanQueue.waits w = [] ∧
    bald_resolve_extract_drain.wait_for_first_visits (table 0#u8 0#u8) (chosen .Inactive) (vec [ask]).deref causes.deref (flags false false false) (scan w) 0#usize = ok (scan u) ∧
      Rounds members ScanWitness.names none () () nothing raise (table 0#u8 0#u8) (begins .Inactive u) (table 3#u8 3#u8) s' ∧ s'.scan.pending.pop = ok (none, z) ∧
      At archives (table 3#u8 3#u8) [user, near, last] s'.flags := by
  obtain ⟨w, good, none_, small⟩ := ScanWitness.no_turns
  obtain ⟨u, first_, held, few⟩ := first_turn (g := .Inactive) good none_ small
  obtain ⟨s', z, rounds, end_⟩ := loop_ends untracked (g := .Inactive) rfl held few
  have own : (vec [ask]).val = [ask] := by simp [vec]
  obtain ⟨ys, at_, same, sorted⟩ := scan_loads inputs seat late (fun ys h => command ys h) (calm held) starts_at no_provider rfl rfl rfl first_visits
    (qs := [slot]) own (fun n q h => by
      rcases n with - | n
      · cases h; exact seed
      · simp at h)
    (fun p mp d md _ _ _ _ _ => by
      rcases List.mem_cons.mp mp with rfl | mp
      case inr =>
        cases List.mem_singleton.mp mp
        rw [show demands .gnu [lib] = [] by decide +kernel] at md; cases md
      have : d = slot.demand := by
        have e : demands .gnu [user] = [slot.demand] := by decide +kernel
        rw [e] at md; simpa using md
      exact ⟨slot, by simp, rfl, this.symm⟩)
    ⟨good, by rw [show (scan w).pending = w from rfl, none_]; exact .refl _, by simp⟩
    ⟨by simp [scan, ScanNames.Fine], fun n h => by obtain ⟨x, hx, -⟩ := h; cases hx⟩ rfl (by rw [own]; rfl) first_ (.inl ⟨rfl, rfl⟩) rounds end_ links
  refine ⟨w, u, s', z, none_, first_, rounds, end_, ?_⟩
  have e : ys = [near, last] := by
    rw [← sorted]; simp [List.filter, show near ≠ user by decide, show last ≠ user by decide, show near ≠ lib by decide, show last ≠ lib by decide]
  rw [e] at at_; simpa [ScanAsks.tab, show near ≠ user by decide, show last ≠ user by decide, show near ≠ lib by decide, show last ≠ lib by decide] using at_

#print axioms pair_loads
end PairWitness
