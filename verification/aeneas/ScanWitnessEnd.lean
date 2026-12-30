import ScanWitness

/-! Every assumption of `scan_loads` holds for the link in `ScanWitness`, and it says that the second member is loaded. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen)
open LinkResolve (Object Defn Demand Served Offers Provides Shelf Place Lazy demands)
namespace ScanWitness
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open DrainRun DrainStep ScanReplay AppendRows ScanStart

abbrev Kept := State (σ := Unit)
def begins (u : Waiting) : Kept := ⟨1#usize, chosen, vec [ask], causes, flags false false, scan u⟩
def nothing : Slice bald_resolve_extract_queue.ReadDefinition := Slice.from [] (by scalar_tac)

/-- The states that the loop visits: the first, and those in which nothing waits. -/
def Visits (u : Waiting) (t : SeedNeeds.Table) (s : Kept) : Prop :=
  (t = table 0#u8 0#u8 ∧ s = begins u) ∨ (ScanTurn.Held order s.scan.pending [] ∧ s.queue.val.length ≤ 2 ^ 32)

theorem hard_giver : hard giver = [] := by decide +kernel
theorem hard_other : hard other = [] := by decide +kernel

theorem plain_walk : ScanScript.Plain turned.map_walk := by simp [turned, chosen, ScanScript.Plain]
theorem no_shadow : turned.group_shadows.entries = [] := rfl

theorem empty_pop {w : Waiting} (h : ScanTurn.Held order w []) {v k i u} : w.pop ≠ ok (some (v, k, i), u) := by
  intro run
  obtain ⟨_, e⟩ := (ScanTurn.turn_exact seat.placed h).1 rfl
  rw [e] at run; have e := AppendRows.ok_inj run; simp at e

/-- The first turn is that of the one reference. -/
theorem turn_is {u : Waiting} (h : ScanTurn.Held order u [turn]) {v k i b s'} (run : Turn members () nothing (table 0#u8 0#u8) (begins u) v k i b s') :
    ∃ w, ScanTurn.Held order w [] ∧ v = first_visit ∧ k = 0#u32 ∧ i = 0#usize ∧ b = true ∧ s'.chosen = turned ∧ s'.queue.val = [ask] ∧ s'.scan = visited w ∧
      s'.head = 1#usize ∧ s'.causes = causes ∧ s'.flags = flags false false := by
  obtain ⟨⟨w', q, q', pop, eq, eq', has⟩, a, b, c⟩ := run
  obtain ⟨w, run, held⟩ := pops h
  have e := AppendRows.ok_inj (run.symm.trans pop)
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
  have own : (vec [ask]).val = [ask] := by simp [vec]
  have now := (takes_turn w q (eq.trans own) nothing (by simp [nothing])).symm.trans has
  have e := AppendRows.ok_inj now
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, e1, e2, e3⟩ := e
  exact ⟨w, held, rfl, rfl, rfl, rfl, e1.symm, by rw [eq', ← e2, eq, ← own]; rfl, e3.symm, a, b, c⟩

theorem none_queued {live : Slice Bool} {head : Nat} {w w' : Waiting} {rows} (h : ScanWait.Queued (σ := Unit) live head w rows w') (e : rows = []) : w' = w := by
  cases h with
  | nil => rfl
  | snoc _ _ _ _ => exact (List.append_ne_nil_of_right_ne_nil _ (by simp) e).elim

theorem calm {u : Waiting} (h : ScanTurn.Held order u [turn]) : Calm members names none () () nothing raise archives [] [user] units place (fun _ => True) (Visits u) where
  used _ _ _ _ _ := trivial
  read := by simp [nothing]
  size := by
    rintro t s (⟨rfl, rfl⟩ | ⟨_, h⟩)
    · simp [begins, vec]
    · exact h
  turns := by
    rintro t s w v k i (⟨rfl, rfl⟩ | ⟨no, _⟩) pop
    · obtain ⟨w', run, _⟩ := pops h
      have e := AppendRows.ok_inj (run.symm.trans pop)
      simp only [Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
      constructor <;> (show 0 < _; scalar_tac)
    · exact (empty_pop no pop).elim
  onward := by
    intro t s live _ _ o _ lazy_ d md _
    rcases (lazy_iff o).mp lazy_ with rfl | rfl
    · rw [hard_other] at md; cases md
    · rw [hard_giver] at md; cases md
  open_ := by
    rintro t s told live w v k i _ (⟨rfl, rfl⟩ | ⟨no, _⟩) _ pop skips
    · exact (ScanDrop.inactive_skips rfl skips).elim
    · exact (empty_pop no pop).elim
  step := by
    rintro t s t' s' (⟨rfl, rfl⟩ | ⟨no, _⟩) round
    · refine .inr ?_
      cases round with
      | over run => obtain ⟨_, _, _, _, _, b, _⟩ := turn_is h run; cases b
      | idle run _ _ =>
        obtain ⟨w, held, _, _, _, _, _, q, e, _⟩ := turn_is h run
        rw [e, q]; exact ⟨held, by simp⟩
      | refuse run _ _ _ =>
        obtain ⟨w, held, _, _, _, _, _, q, e, _⟩ := turn_is h run
        dsimp only
        rw [e, q]; exact ⟨held, by simp⟩
      | @load s1 v k i admitted_ _ after noted causes' queue' flags' seen' q j scan2 q2 q3 _ run here want admits takes raised note e2 moves e3 h1 h2 h3 h4 =>
        obtain ⟨w, held, rfl, rfl, rfl, _, ec, eq, es, eh, ek, ef⟩ := turn_is h run
        rw [eq] at here
        cases (Option.some.inj here : ask = q)
        rw [ef] at want
        obtain ⟨j', ej, want'⟩ := wants
        cases AppendRows.ok_inj (want'.symm.trans want)
        rw [ec, admitted] at admits
        obtain ⟨-, rfl⟩ := Prod.mk.inj (AppendRows.ok_inj admits)
        have at_j : archives.member j.val = some giver := by simp [archives, ej]
        rcases takes.what with ⟨none_, _⟩ | ⟨row', symbols, marks, noted0, cause, before, listed, archive, claim, res, recorded, note0, cause_, hl, archive_, _, raise_, rest⟩
        · obtain ⟨r, _, hr, _⟩ := (inputs (used := fun _ => True)).rows _ _ at_j
          rw [hr] at none_; cases AppendRows.ok_inj none_
        cases res with
        | Err e => obtain ⟨_, h⟩ := rest; cases h
        | Ok u0 =>
        obtain ⟨commons, r, I, rows, it, rl, eafter, given, vals, run_, _⟩ := rest
        subst eafter
        obtain ⟨es', wrote, wrotes⟩ := raises_exact raise_
        have track : ScanKeeps.Same turned recorded :=
          (((ScanKeeps.Same.trans (c := turned) (d := { turned with triggers := marks }) ⟨rfl, rfl, rfl, rfl, rfl⟩ (ScanKeeps.noted note0))).trans (ScanKeeps.caused cause_)).trans (ScanKeeps.writes_keep wrotes)
        have plain : ScanScript.Plain recorded.map_walk := by rw [track.1]; exact plain_walk
        obtain ⟨_, _, _, _, _, pend, _⟩ := noted_keeps (by exact plain) note
        obtain ⟨r2, ds, hr, thin, reads⟩ := (inputs (used := fun _ => True)).rows _ _ at_j
        rw [hard_giver] at thin; cases thin
        cases Option.some.inj (AppendRows.ok_inj (hr.symm.trans symbols))
        have at' := (inputs (used := fun _ => True)).raises _ _ _ flags' _ _ _ _ starts_at at_j symbols (raised _ symbols) (by rw [← ef]; exact takes.flag)
        obtain ⟨entries', causes1, new, e, all, adds⟩ := rows_exact names rows (own := fun _ => none) given (by rw [hard_giver]; exact reads _ hl _ vals)
          (fun _ _ _ _ => PickNotes.unshadowed (track.2.1 ▸ no_shadow)) (fun _ _ e h => (at'.shared _ e h).mp) (fun _ _ _ _ _ _ _ h => by cases h) run_
        cases e
        have none_new : new = [] := by
          rw [hard_giver] at adds; cases adds; rfl
        subst none_new
        obtain ⟨timed, each, eq3, queued⟩ := ScanWait.waits_exact (σ := Unit) members () _ _ j moves
        have back : q2.val = [ask] := by rw [e2, all, eq]; rfl
        rw [back, eh] at each eq3
        cases each
        rw [e3, eq3, none_queued queued rfl, pend, es]
        exact ⟨held, by simp⟩
    · cases round with
      | over run => obtain ⟨⟨_, _, _, pop, _⟩, _⟩ := run; exact (empty_pop no pop).elim
      | idle run _ _ => obtain ⟨⟨_, _, _, pop, _⟩, _⟩ := run; exact (empty_pop no pop).elim
      | refuse run _ _ _ => obtain ⟨⟨_, _, _, pop, _⟩, _⟩ := run; exact (empty_pop no pop).elim
      | load run => obtain ⟨⟨_, _, _, pop, _⟩, _⟩ := run; exact (empty_pop no pop).elim

/-- The queue at the start, with the file and the demand of its entry. -/
def slot : Slot := ⟨user, ⟨user, ⟨1, false⟩, false⟩, ask⟩

theorem links : LinkResolve.Links [] units [user, giver] :=
  .unit (.more (live := []) (.stop (by decide +kernel))) .done

theorem loop_ends {u : Waiting} (h : ScanTurn.Held order u [turn]) : ∃ s' z, Rounds members names none () () nothing raise (table 0#u8 0#u8) (begins u) (table 3#u8 0#u8) s' ∧
    s'.scan.pending.pop = ok (none, z) := by
  obtain ⟨w, pop, held⟩ := pops h
  obtain ⟨j, ej, want⟩ := wants
  obtain ⟨c, note⟩ := notes w j ej
  have own : (vec [ask]).val = [ask] := by simp [vec]
  let q : Slice SeedNeeds.Entry := (vec [ask]).deref
  have eq : q.val = [ask] := by simp [q, vec, alloc.vec.Vec.deref]
  obtain ⟨q3, moves, e3⟩ := nothing_new w q eq j (flags false true)
  let mid : Kept := ⟨1#usize, turned, vec [ask], causes, flags false false, visited w⟩
  let last : Kept := ⟨1#usize, c, vec [ask], causes, flags false true, visited w⟩
  obtain ⟨z, stop⟩ := (ScanTurn.turn_exact seat.placed held).1 rfl
  refine ⟨last, z, .cons ?_ .nil, stop⟩
  have turn_ : Turn members () nothing (table 0#u8 0#u8) (begins u) first_visit 0#u32 0#usize true mid :=
    ⟨⟨w, q, q, pop, by rw [eq]; exact own.symm, by rw [eq]; exact own, takes_turn w q eq nothing (by simp [nothing])⟩, rfl, rfl, rfl⟩
  refine .load (q := ask) (j := j) (s1 := mid) (admitted := turned) (after := turned) (noted := c) (scan2 := visited w) (q2 := q) (q3 := q3) turn_ ?_ want (admitted j)
    (round_takes j ej _) ?_ note (eq.trans own.symm) moves (own.trans e3.symm) (by rw [own]; rfl) rfl rfl rfl
  · rw [show mid.queue.val = [ask] from own]; rfl
  · intro row_ hr
    rcases rows_ hr with ⟨e, _⟩ | ⟨_, rfl⟩
    · omega
    · exact raises

theorem no_provider (n : Std.Usize) : ClaimStep.got chosen n = none := by
  simp [ClaimStep.got, chosen]

theorem first_visits : ∃ vs, chosen.visits = ok (some vs) ∧ ∀ (i : Std.Usize) v p, archives.file i.val = some p → vs.val[i.val]? = some v →
    ScanVisits.To archives.base.order v i.val ∧ v.pass.val = 0 := by
  refine ⟨(vec [(⟨4#u32, 0#u32, 0#u32⟩ : Visit), ⟨4#u32, 0#u32, 1#u32⟩, ⟨4#u32, 0#u32, 1#u32⟩]).deref, ?_, fun i v p file at_ => ?_⟩
  · unfold bald_resolve_extract_chosen.Chosen.visits
    rfl
  · rcases files file with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at at_ ⊢ <;> cases at_
    · exact ⟨⟨ranks_.1.symm, first_.1.symm⟩, rfl⟩
    · exact ⟨⟨ranks_.2.1.symm, first_.2.1.symm⟩, rfl⟩
    · exact ⟨⟨ranks_.2.2.symm, first_.2.2.symm⟩, rfl⟩

/-- The one named file defines nothing. So no named file comes behind an archive with its names. -/
theorem late {G : GroupShadow.Shaded} {used : Object → Prop} (empty : G.entries = []) : Late members () archives [] [user] [user] units place spot G used :=
  .of_early (built _ _) seat (command [] (by simp)).line empty fun d _ _ ⟨o, ho, x, hx, _⟩ => by
    cases List.mem_singleton.mp ho; cases hx

theorem seed : Seed archives [] [user] units place causes.val 0 slot where
  user := by simp [slot]
  out := by simp
  ask := by decide +kernel
  hard := rfl
  open_ := by
    constructor
    · rintro ⟨o, ho, ⟨x, hx, -⟩, -⟩
      cases List.mem_singleton.mp ho; cases hx
    · rintro ⟨o, ho, -, x, hx, -⟩
      cases List.mem_singleton.mp ho; cases hx
  made := ⟨0#usize, 0#u32, spelt, nameRef 4#usize, false, _, by simp [archives, slot], by simp [archives, slot], asked, rfl, .inl rfl, by simp [causes, vec], rfl⟩
  kept := fun h => by cases h

/-- **The assumptions of `scan_loads` hold together**, and it says that Bald loads the second member. -/
theorem loads : ∃ (w u : Waiting) (s' : Kept) (z : Waiting), ScanQueue.waits w = [] ∧
    bald_resolve_extract_drain.wait_for_first_visits (table 0#u8 0#u8) chosen (vec [ask]).deref causes.deref (flags false false) (scan w) 0#usize = ok (scan u) ∧
      Rounds members names none () () nothing raise (table 0#u8 0#u8) (begins u) (table 3#u8 0#u8) s' ∧ s'.scan.pending.pop = ok (none, z) ∧
      At archives (table 3#u8 0#u8) [user, giver] s'.flags := by
  obtain ⟨w, good, none_, small⟩ := no_turns
  obtain ⟨u, first_, good', perm⟩ := first_turn good none_ small
  obtain ⟨s', z, rounds, end_⟩ := loop_ends (held good' perm)
  have own : (vec [ask]).val = [ask] := by simp [vec]
  obtain ⟨ys, at_, same, sorted⟩ := scan_loads inputs seat (late rfl) (fun ys h => (command ys h).line) (calm (held good' perm)) starts_at no_provider rfl rfl rfl first_visits
    (qs := [slot]) own (fun n q h => by
      rcases n with - | n
      · cases h; exact seed
      · simp at h)
    (fun p mp d md _ _ _ _ _ => by
      simp at mp; subst mp
      have : d = slot.demand := by
        have e : demands .gnu [ScanWitness.user] = [slot.demand] := by decide +kernel
        rw [e] at md; simpa using md
      exact ⟨slot, by simp, rfl, this.symm⟩)
    ⟨good, by rw [show (scan w).pending = w from rfl, none_]; exact .refl _, by simp⟩
    ⟨by simp [scan, seen, ScanNames.Fine], fun n h => by obtain ⟨x, hx, -⟩ := h; cases hx⟩ rfl (by rw [own]; rfl) first_ (.inl ⟨rfl, rfl⟩) rounds end_ links
  refine ⟨w, u, s', z, none_, first_, rounds, end_, ?_⟩
  have e : ys = [giver] := by
    rw [← sorted]; simp [List.filter, show giver ≠ user by decide]
  rw [e] at at_; simpa [ScanAsks.tab, show giver ≠ user by decide] using at_

#print axioms loads
end ScanWitness
