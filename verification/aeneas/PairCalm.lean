import PairWitness
import ScanAfter

/-! The states that the scan can reach for the link in `PairWitness`, and why each meets `Calm`. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_lazy_table bald_resolve_extract_pipeline.bald_resolve_lazy_providers
open LinkResolve (Object Defn Demand Served Offers Provides Shelf Place Lazy demands)
namespace PairWitness
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open DrainRun DrainStep ScanReplay AppendRows
open ProviderPick (number several label)
open ScanWitness (vec mem nameRef spelt Visit Waiting Chosen)

abbrev Kept := ScanReplay.State (σ := Unit)
def nothing : Slice bald_resolve_extract_queue.ReadDefinition := Slice.from [] (by scalar_tac)

abbrev Tracking := bald_resolve_group_passes.tracking.GroupTracking (σ := Unit)
variable {g : Tracking}

/-- The reference of the named file. -/
def ask : SeedNeeds.Entry := ⟨one, some (mem 2#u32), mem 2#u32, false, false, false, false, false, false, false, false⟩
def chosen (g : Tracking) : Chosen := { ScanWitness.chosen with group_passes := g, group_shadows := shadows, order := .Scan (vec [⟨5#u32, 0#u32, 0#u32⟩, ⟨5#u32, 0#u32, 1#u32⟩, ⟨5#u32, 0#u32, 2#u32⟩, ⟨5#u32, 0#u32, 2#u32⟩, ⟨5#u32, 0#u32, 4#u32⟩]) }
def causes : AppendRows.Causes := vec [(spelt, .File (0#u32))]
def scan (w : Waiting) : ScanWitness.Scan := ⟨w, (), none, ⟨0#u32, 0#u32, 0#u32⟩, .Sparse ⟨[]⟩⟩
def begins (g : Tracking) (u : Waiting) : Kept := ⟨1#usize, chosen g, vec [ask], causes, flags false false false, scan u⟩
def turn : ScanTurn.Spot := ⟨0, 1, ⟨5#u32, 0#u32, 1#u32⟩, 0#u32⟩

/-- What the run asks of the tracker of the group passes, of which `G n` holds: it makes the visits of a first pass, and can note a member.
`n` counts the notes. -/
structure Follows (G : Nat → Tracking → Prop) : Prop where
  visit : ∀ {n g} {v : Visit}, G n g → v.pass = 0#u32 → ∃ g', bald_resolve_group_passes.tracking.GroupTracking.allows g v = ok (true, g') ∧ G n g'
  member : ∀ {n g t} {i : Std.Usize} {v : Visit} {r : Row}, G n g → (∀ x, some x ∈ r.2.2.val → ∃ s, EntryRef.definition_state x t = ok s) → n + 3 * r.1.val.length < Std.Usize.max →
    ∃ g', bald_resolve_group_passes.tracking.GroupTracking.extracted ScanWitness.names g t (i, v) r.1 r.2.1 r.2.2 () = ok g' ∧ G (n + 3 * r.1.val.length) g'
  still : ∀ {n g g' t} {i : Std.Usize} {v : Visit} {r : Row}, G n g → bald_resolve_group_passes.tracking.GroupTracking.extracted ScanWitness.names g t (i, v) r.1 r.2.1 r.2.2 () = ok g' → ∃ n', G n' g'

/-- The table lists no visits that the scan passes over, so the tracker isn't asked for one. -/
theorem over_same {t : LazyTable} {c c' : Chosen} {p p'} {n : Std.U128} (run : bald_resolve_extract_drain.pass_over t c p n = ok (c', p')) : c'.group_passes = c.group_passes := by
  have loop_ : bald_resolve_extract_drain.pass_over_loop p t c.map_walk c.group_passes n = ok (c.map_walk, c.group_passes, p) := by
    unfold bald_resolve_extract_drain.pass_over_loop
    rw [ScanWitness.unroll_loop]
    refine (Straight.pass (x := ControlFlow.done (c.map_walk, c.group_passes, p)) ?_ _).trans rfl
    unfold bald_resolve_extract_drain.pass_over_loop.body
    exact (Straight.pass (x := none) rfl _).trans rfl
  unfold bald_resolve_extract_drain.pass_over at run
  have run := (Straight.pass loop_ _).symm.trans run
  cases AppendRows.ok_inj run
  rfl

/-- `group_shadow` finds the library, which has the name of the reference. But GNU ld reads the library after the member, so the answer is no. -/
theorem unshadowed {c : Chosen} (noted_ : c.group_shadows = shadows) (scan_ : ∃ vs, c.order = .Scan vs) (visit : c.visit = ⟨5#u32, 0#u32, 1#u32⟩) {F : Type}
    {inst : core.ops.function.FnOnce F Unit Bool} {l : F} (l_ : inst.call_once l () = ok false) :
    bald_resolve_extract_chosen.Chosen.group_shadow inst c order two 1#usize l = ok false := by
  have rank (i : Std.Usize) (h : i.val < 5) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) order.rank i = ok 5#u32 := by
    rw [alloc.vec.Vec.index_slice_index]
    rcases five_files h with e | e | e | e | e <;> simp [alloc.vec.Vec.index_usize, order, vec, e]
  have start_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) order.start 4#usize = ok 4#u32 := by
    rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, order, vec]
  have key_ : order.key 4#usize 1#usize = ok (0#u8, 4#usize) := by
    unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.key
    refine (ite_eq_right (by decide)).trans ?_
    refine (Straight.pass (rank _ (by decide)) _).trans ((Straight.pass (rank _ (by decide)) _).trans ?_)
    exact (ite_eq_left rfl).trans (ite_eq_left (by decide))
  have read_ : order.read 4#usize = ok ⟨5#u32, 0#u32, 4#u32⟩ := by
    unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.read
    exact (Straight.pass (rank _ (by decide)) _).trans ((Straight.pass start_ _).trans rfl)
  unfold bald_resolve_extract_chosen.Chosen.group_shadow
  rw [noted_]
  refine (Straight.pass (x := false) rfl _).trans ?_
  refine (ite_eq_right (by decide)).trans ?_
  refine (Straight.pass l_ _).trans ?_
  unfold bald_resolve_extract_chosen.Chosen.group_shadowed
  rw [noted_, visit]
  refine (Straight.pass names_.2.2.2.2 _).trans ?_
  refine (Straight.pass (x := some (noted 4#usize)) ?_ _).trans ?_
  · rw [std.collections.hash.map.HashMap.get.spec _ _ _ 2#usize id (fun _ _ => rfl) (fun _ => rfl)]
    exact congrArg ok (by simp [shadows])
  refine (Straight.pass (x := some 4#usize) ?_ _).trans ?_
  · refine (Straight.pass (x := 4#usize) ?_ _).trans rfl
    refine (Straight.pass (r := lift (core.convert.num.FromUsizeBool.from false)) (x := 0#usize) (congrArg ok (UScalar.eq_of_val_eq rfl)) _).trans ?_
    simp [Array.index_usize, noted]
  refine (ite_eq_right (by simp [UScalar.eq_equiv, core.num.Usize.MAX]; scalar_tac)).trans ?_
  refine (ite_eq_right (by decide)).trans ?_
  refine (Straight.pass key_ _).trans ?_
  refine (ite_eq_right (by decide)).trans ?_
  obtain ⟨vs, scan_⟩ := scan_
  refine (Straight.pass (x := true) (by unfold bald_resolve_extract_chosen.Chosen.in_order; rw [scan_]) _).trans ?_
  refine (ite_eq_left rfl).trans ?_
  exact (Straight.pass read_ _).trans ((GroupShadow.code_lt _ _).trans (congrArg ok (by decide)))

/-- Input 1 is loaded, and its reference to input 3 waits. -/
def Middle (G : Tracking → Prop) (t : SeedNeeds.Table) (s : Kept) : Prop :=
  At archives t [user, near] s.flags ∧ ScanAfter.Plain G shadows s.chosen ∧ s.head.val = s.queue.val.length ∧ s.queue.val.length = 2 ∧
    ∃ q x, s.queue.val[x.position]? = some q ∧ ScanTurn.Held order s.scan.pending [x] ∧ q.upgrade_common = false ∧ q.entry = two ∧ q.member = some (mem 4#u32) ∧
      x.visit.pass.val = 0 ∧ x.sweep.val = 0

def Visits (G : Tracking → Prop) (g : Tracking) (u : Waiting) (t : SeedNeeds.Table) (s : Kept) : Prop :=
  (t = table 0#u8 0#u8 ∧ s = begins g u) ∨ Middle G t s ∨ (ScanTurn.Held order s.scan.pending [] ∧ s.queue.val.length ≤ 2)

theorem empty_pop {w : Waiting} (h : ScanTurn.Held order w []) {v k i u} : w.pop ≠ ok (some (v, k, i), u) := by
  intro run
  obtain ⟨_, e⟩ := (ScanTurn.turn_exact seat.placed h).1 rfl
  rw [e] at run; have e := AppendRows.ok_inj run; simp at e

theorem level (o : Object) : (place o).unit = 0 := by
  unfold place; split <;> [rfl; (split <;> [rfl; (split <;> [rfl; (split <;> rfl)])])]

/-- The member that a reference wants is its own. -/
theorem wanted_is {q : SeedNeeds.Entry} {t : SeedNeeds.Table} {fl : Slice Bool} {k : MemberIndex} {j : Std.Usize} (mine : q.member = some k)
    (run : q.wanted t fl = ok (some j)) : j.val = number k ∧ q.target = ok j ∧ fl.val[j.val]? = some false := by
  obtain ⟨n, index, en⟩ := ProviderPick.index_exact k
  unfold bald_resolve_extract_queue.QueueEntry.wanted at run
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | true => cases AppendRows.ok_inj run
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨cf, h, run⟩ := bound run
    rw [mine] at h
    cases AppendRows.ok_inj (show ok (core.ops.control_flow.ControlFlow.Continue k) = ok cf from h)
    dsimp only at run
    obtain ⟨n', h, run⟩ := bound run
    cases AppendRows.ok_inj (index.symm.trans h)
    obtain ⟨on, h, run⟩ := bound run
    have off := ScanWait.index_found h
    cases on with
    | true => cases AppendRows.ok_inj run
    | false =>
      cases AppendRows.ok_inj run
      refine ⟨en, ?_, off⟩
      unfold bald_resolve_extract_queue.QueueEntry.target
      rw [mine]; simpa [lift, core.option.Option.unwrap_or] using index

/-- What input 1 adds to the queue: a reference to input 3, or nothing. -/
theorem asks_of_near {t : SeedNeeds.Table} {live : List Object} {fl : Slice Bool} {j : Std.Usize} {new : List Slot} (at_ : At archives t live fl) (ej : j.val = 1)
    (adds : Appended archives t fl (fun _ => none) j near (hard near) new) :
    new = [] ∨ ∃ p, new = [p] ∧ p.entry.entry = two ∧ p.entry.member = some (mem 4#u32) ∧ p.entry.upgrade_common = false := by
  rw [hards.1] at adds
  cases adds with
  | cons head rest =>
    cases rest
    rw [List.append_nil]
    unfold Appends at head
    rw [show archives.entry (⟨near, ⟨2, false⟩, false⟩ : Demand).ref.key = some two from rfl] at head
    obtain ⟨F, inst, hidden, b, _, _, rest⟩ := head
    cases b with
    | false => rw [ite_eq_right (by decide)] at rest; exact .inl rest.1
    | true =>
      rw [ite_eq_left rfl] at rest
      obtain ⟨r, made, rfl⟩ := rest
      have pick : t.pick two j = ok (mem 4#u32) := (at_.steady 2 two j near rfl (by rw [ej]; rfl)).trans (pick_two _ _ j)
      obtain ⟨r', made', shape⟩ := MemberReference.queued fl false pick (at_.inside 3 last rfl) fun i _ => MemberReference.blocks_free (by rw [at_.order]; rfl) i j
      cases AppendRows.ok_inj (made'.symm.trans made)
      rcases shape with ⟨_, rfl⟩ | ⟨_, q, rfl, new_⟩
      · exact .inl rfl
      · exact .inr ⟨_, rfl, new_.entry, new_.member, new_.ordinary⟩

theorem one_added {fl : Slice Bool} {head : Nat} {rows l} (h : ScanWait.Added fl head rows l) (r : ScanWait.Row) (e : rows = [r]) :
    l = [] ∨ ∃ m, r.1.target = ok m ∧ l = [⟨head, m.val, r.2.1, r.2.2⟩] := by
  have none_ {rows l} (h : ScanWait.Added fl head rows l) (e : rows = []) : l = [] := by
    cases h with
    | nil => rfl
    | loaded _ _ _ => simp at e
    | waits _ _ _ => simp at e
  cases h with
  | nil => cases e
  | @loaded rows l row m before target on =>
    obtain ⟨rfl, -⟩ : rows = [] ∧ row = r := by simpa using List.append_eq_singleton_iff.mp e
    exact .inl (none_ before rfl)
  | @waits rows l row m before target off =>
    obtain ⟨rfl, rfl⟩ : rows = [] ∧ row = r := by simpa using List.append_eq_singleton_iff.mp e
    rw [none_ before rfl]
    exact .inr ⟨m, target, rfl⟩

theorem none_queued {fl : Slice Bool} {head : Nat} {w w' : Waiting} {rows} (h : ScanWait.Queued (σ := Unit) fl head w rows w') (e : rows = []) : w' = w := by
  cases h with
  | nil => rfl
  | snoc _ _ _ _ => exact (List.append_ne_nil_of_right_ne_nil _ (by simp) e).elim

/-- The turn of a reference to input 3 comes in the first pass. -/
theorem moved_last {q : SeedNeeds.Entry} {j : Std.Usize} {r : ScanWait.Row} (ej : j.val = 1) (mine : q.member = some (mem 4#u32))
    (run : ScanWait.moved members () order turn.visit turn.sweep j q = ok r) : ∃ i : Std.Usize, i.val = 3 ∧ r.1 = q ∧ q.target = ok i ∧ ScanVisits.To order r.2.1 3 ∧
      r.2.1.pass.val = 0 ∧ r.2.2.val = 0 := by
  obtain ⟨i, index, ei⟩ := ProviderPick.index_exact (mem 4#u32)
  have ei : i.val = 3 := ei
  have target : q.target = ok i := by
    unfold bald_resolve_extract_queue.QueueEntry.target
    rw [mine]; simpa [lift, core.option.Option.unwrap_or] using index
  obtain ⟨v, t, next, to_, due_⟩ := ScanVisits.sweep_exact seat.placed i j (by rw [ei]; show 3 < order.rank.val.length; rw [length_.1]; decide)
    (by rw [ej]; show 1 < order.rank.val.length; rw [length_.1]; decide) (fun e => by rw [e] at ei; omega) turn.visit turn.sweep
    (by rw [ej]; exact ⟨(ranks 1 (by decide)).symm, first.2.1.symm⟩) (by rw [ei]; exact Nat.le_of_eq (ranks 3 (by decide)).symm) (by show 0 < _; scalar_tac) (by show 0 < _; scalar_tac)
  unfold ScanWait.moved at run
  obtain ⟨_, h1, run⟩ := bound run
  cases AppendRows.ok_inj (target.symm.trans h1)
  obtain ⟨_, h2, run⟩ := bound run
  cases AppendRows.ok_inj (next.symm.trans h2)
  obtain ⟨same, _, run⟩ := bound run
  have r_ : r = (q, v, t) := by
    split at run
    · rw [ite_eq_right (show ¬i < j from by show ¬i.val < j.val; omega)] at run
      exact (AppendRows.ok_inj run).symm
    · exact (AppendRows.ok_inj run).symm
  subst r_
  have size : (wide archives [] named units place).size 0 = 4 := by simp [LinkResolve.Table.size, wide, units]
  rw [ei, ej, spots.2.1, spots.2.2.2.1] at due_
  simp only [ScanVisits.due, LinkResolve.Due.next, size, turn] at due_
  refine ⟨i, ei, rfl, target, by rw [← ei]; exact to_, ?_, ?_⟩
  · have := congrArg LinkResolve.Due.visit due_
    simp at this; omega
  · have := congrArg LinkResolve.Due.sweep due_
    simp at this; exact this

theorem quiet {G : Nat → Tracking → Prop} (follows : Follows G) {n0 : Nat} (hg : G n0 g) {u : Waiting} (h : ScanTurn.Held order u [turn]) :
    Quiet members ScanWitness.names none () () nothing raise archives [] named units place (fun _ => True) (Visits (fun g => ∃ n, G n g) g u) where
  used _ _ _ _ _ := trivial
  read := by simp [nothing]
  size := by
    rintro t s (⟨rfl, rfl⟩ | m | ⟨_, h⟩)
    · simp [begins, vec]
    · rw [m.2.2.2.1]; decide
    · exact Nat.le_trans h (by decide)
  turns := by
    rintro t s w v k i (⟨rfl, rfl⟩ | ⟨_, _, _, _, q, x, _, held, _, _, _, p, s0⟩ | ⟨no, _⟩) pop
    · obtain ⟨x, rest, i', w', run, _, split_, _⟩ := (ScanTurn.turn_exact seat.placed h).2 (by simp)
      have e := AppendRows.ok_inj (run.symm.trans pop)
      simp only [Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
      have := split_.mem_iff.mpr List.mem_cons_self
      cases List.mem_singleton.mp this
      constructor <;> (show 0 < _; scalar_tac)
    · obtain ⟨y, rest, i', w', run, _, split_, _⟩ := (ScanTurn.turn_exact seat.placed held).2 (by simp)
      have e := AppendRows.ok_inj (run.symm.trans pop)
      simp only [Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
      have := split_.mem_iff.mpr List.mem_cons_self
      cases List.mem_singleton.mp this
      rw [p, s0]
      constructor <;> scalar_tac
    · exact (empty_pop no pop).elim
  onward := by
    intro t s live _ _ o _ _ d _ _ _ _
    rw [level]; exact Nat.zero_le _
  step := by
    have over_ {t : LazyTable} {c c' : Chosen} {p p'} {n : Std.U128} (hc : ∃ n, G n c.group_passes) (run : bald_resolve_extract_drain.pass_over t c p n = ok (c', p')) : ∃ n, G n c'.group_passes := by
      rw [over_same run]; exact hc
    have allow_ {v : Visit} (first : v.pass = 0#u32) {g g' : Tracking} {b} (hc : ∃ n, G n g) (run : bald_resolve_group_passes.tracking.GroupTracking.allows g v = ok (b, g')) : ∃ n, G n g' := by
      obtain ⟨n, hc⟩ := hc
      obtain ⟨g1, run1, h1⟩ := follows.visit hc first
      cases AppendRows.ok_inj (run1.symm.trans run)
      exact ⟨n, h1⟩
    have extracts {g g' : Tracking} {t : LazyTable} {i : Std.Usize} {v : Visit} {r : Row} (hc : ∃ n, G n g)
        (run : bald_resolve_group_passes.tracking.GroupTracking.extracted ScanWitness.names g t (i, v) r.1 r.2.1 r.2.2 () = ok g') : ∃ n, G n g' := by
      obtain ⟨n, hc⟩ := hc
      exact follows.still hc run
    rintro t s t' s' (⟨rfl, rfl⟩ | ⟨at_, plain, full, two_, q, x, here, held, kind, entry_, mine, p0, s0⟩ | ⟨no, _⟩) round
    · have targets : ∃ i : Std.Usize, ask.target = ok i ∧ (flags false false false).val[i.val]? = some false := by
        obtain ⟨i, index, ei⟩ := ProviderPick.index_exact (mem 2#u32)
        have ei : i.val = 1 := ei
        exact ⟨i, by unfold bald_resolve_extract_queue.QueueEntry.target; simpa [lift, ask, core.option.Option.unwrap_or] using index, by rw [ei]; simp [flags]⟩
      obtain ⟨i0, target0, off0⟩ := targets
      have own : (begins g u).queue.val = [ask] := by simp [begins, vec]
      have plain0 : ScanAfter.Plain (fun g => ∃ n, G n g) shadows (begins g u).chosen := ⟨rfl, ⟨rfl, _, rfl⟩, _, hg⟩
      have after {v k i b s'} (run : Turn members () nothing (table 0#u8 0#u8) (begins g u) v k i b s') :=
        ScanAfter.after_turn seat.placed (x := turn) (q := ask) (s := begins g u) h (by rw [own]; rfl) rfl plain0 over_ (allow_ rfl) target0 off0 run
      cases round with
      | over run => obtain ⟨_, _, _, held, e, _⟩ := after run; exact .inr (.inr ⟨held, by rw [e, own]; decide⟩)
      | idle run _ _ => obtain ⟨_, _, _, held, e, _⟩ := after run; exact .inr (.inr ⟨held, by rw [e, own]; decide⟩)
      | refuse run _ _ _ => obtain ⟨_, _, _, held, e, _⟩ := after run; exact .inr (.inr ⟨held, by show _ ≤ 2; dsimp only; rw [e, own]; decide⟩)
      | @load s1 v k i admitted_ _ after_ noted causes' queue' flags' seen' q j scan2 q2 q3 _ run here want admits takes raised note e2 moves e3 h1 h2 h3 h4 =>
        obtain ⟨rfl, rfl, ei, held, eq, calm1, eh, ek, ef, visited⟩ := after run
        rw [eq, own, ei] at here
        cases (Option.some.inj here : ask = q)
        obtain ⟨ej, _, _⟩ := wanted_is (k := mem 2#u32) rfl want
        have ej : j.val = 1 := ej
        have shade_near : ∀ c : Chosen, c.group_shadows = shadows → (∃ vs, c.order = .Scan vs) → c.visit = turn.visit → ∀ d ∈ hard near, ∀ e, archives.entry d.ref.key = some e →
            ∀ row, members.call () j = ok (some row) → ∀ (F : Type) (inst : core.ops.function.FnOnce F Unit Bool) (h : F), (inst.call_once h () = ok false ∨ AppendRows.Local archives row.2.1 row.2.2 d) →
              bald_resolve_extract_chosen.Chosen.group_shadow inst c order e j h ≠ ok true := by
          intro c noted_ scan_ visit d md e he row hr F inst h hides
          rw [hards.1] at md
          cases List.mem_singleton.mp md
          cases Option.some.inj (show some two = some e from he)
          cases Option.some.inj (AppendRows.ok_inj ((call.1 ej).symm.trans hr))
          obtain rfl : j = 1#usize := UScalar.eq_of_val_eq ej
          rw [unshadowed noted_ scan_ visit (hides.resolve_right (by rintro ⟨r, ⟨m, hm, _⟩, _⟩; simp [PairWitness.row] at hm))]
          simp
        have at1 : At archives (table 0#u8 0#u8) [user] s1.flags := by rw [ef]; exact starts_at
        obtain ⟨new, timed, at', plain', adds, each, eq3, queued⟩ := ScanAfter.after_load (inputs (used := fun _ => True)) at1 (o := near) (by rw [ej]; rfl) (fun _ ask => unhidden ((lazy_iff _).mpr (by simp)) ask) rfl calm1 (visited rfl) shade_near (fun hc _ => extracts hc)
          (by rw [eh, eq, own]; rfl) admits takes raised note e2 moves e3 h2 h4
        rcases asks_of_near at' ej adds with rfl | ⟨p, rfl, entry_, mine, kind⟩
        · cases each
          refine .inr (.inr ⟨by rw [none_queued queued rfl]; exact held, by rw [eq3, eq, own]; decide⟩)
        · cases each with
          | @cons _ r _ rest hr nil_ =>
          cases nil_
          obtain ⟨i3, e3_, same, target, to_, pass, sweep⟩ := moved_last ej mine hr
          have headed : s1.head.val = 1 := by rw [eh]; rfl
          obtain ⟨l, added, held'⟩ := ScanWait.added_exact queued held (by simp) (by rw [headed]; scalar_tac) (by rw [headed]; simp) (by
            intro row mr n hn
            cases List.mem_singleton.mp mr
            rw [same, target] at hn
            cases AppendRows.ok_inj hn
            rw [e3_]
            exact ⟨by decide, by show 3 < order.rank.val.length; rw [length_.1]; decide, to_⟩)
          rw [List.append_nil] at held'
          have long : s'.queue.val.length = 2 := by rw [eq3, eq, own]; rfl
          rcases one_added added r rfl with rfl | ⟨n, hn, rfl⟩
          · exact .inr (.inr ⟨held', by rw [long]⟩)
          · refine .inr (.inl ⟨at', plain', h1, long, p.entry, _, ?_, held', kind, entry_, mine, pass, sweep⟩)
            show s'.queue.val[s1.head.val]? = _
            rw [headed, eq3, eq, own, ← same]; rfl
    · obtain ⟨i0, index, ei0⟩ := ProviderPick.index_exact (mem 4#u32)
      have ei0 : i0.val = 3 := ei0
      have target0 : q.target = ok i0 := by
        unfold bald_resolve_extract_queue.QueueEntry.target
        rw [mine]; simpa [lift, core.option.Option.unwrap_or] using index
      have off0 : s.flags.val[i0.val]? = some false := by
        rw [ei0]
        have inside := at_.inside 3 last rfl
        have := (not_congr (at_.flag 3 last rfl)).mpr (by decide)
        rw [List.getElem?_eq_getElem inside] at this ⊢
        simpa using this
      have after {v k i b s'} (run : Turn members () nothing t s v k i b s') :=
        ScanAfter.after_turn seat.placed (x := x) (q := q) held here kind plain over_ (allow_ (UScalar.eq_of_val_eq p0)) target0 off0 run
      cases round with
      | over run => obtain ⟨_, _, _, held, e, _⟩ := after run; exact .inr (.inr ⟨held, by rw [e, two_]⟩)
      | idle run _ _ => obtain ⟨_, _, _, held, e, _⟩ := after run; exact .inr (.inr ⟨held, by rw [e, two_]⟩)
      | refuse run _ _ _ => obtain ⟨_, _, _, held, e, _⟩ := after run; exact .inr (.inr ⟨held, by show _ ≤ 2; dsimp only; rw [e, two_]⟩)
      | @load s1 v k i admitted_ _ after_ noted causes' queue' flags' seen' q' j scan2 q2 q3 _ run here' want admits takes raised note e2 moves e3 h1 h2 h3 h4 =>
        obtain ⟨rfl, rfl, ei, held, eq, calm1, eh, ek, ef, visited⟩ := after run
        rw [eq, ei, here] at here'
        cases Option.some.inj here'
        obtain ⟨ej, _, _⟩ := wanted_is mine want
        have ej : j.val = 3 := ej
        obtain ⟨new, timed, at', plain', adds, each, eq3, queued⟩ := ScanAfter.after_load (inputs (used := fun _ => True)) (by rw [ef]; exact at_) (o := last) (by rw [ej]; rfl) (fun _ ask => unhidden ((lazy_iff _).mpr (by simp)) ask) kind calm1 (visited rfl) (fun _ _ _ _ d md => by rw [hards.2.2] at md; cases md) (fun hc _ => extracts hc)
          (by rw [eh, eq]; exact full) admits takes raised note e2 moves e3 h2 h4
        rw [hards.2.2] at adds
        cases adds
        cases each
        refine .inr (.inr ⟨by rw [none_queued queued rfl]; exact held, by rw [eq3, eq]; simp [two_]⟩)
    · cases round with
      | over run => obtain ⟨⟨_, _, _, pop, _⟩, _⟩ := run; exact (empty_pop no pop).elim
      | idle run _ _ => obtain ⟨⟨_, _, _, pop, _⟩, _⟩ := run; exact (empty_pop no pop).elim
      | refuse run _ _ _ => obtain ⟨⟨_, _, _, pop, _⟩, _⟩ := run; exact (empty_pop no pop).elim
      | load run => obtain ⟨⟨_, _, _, pop, _⟩, _⟩ := run; exact (empty_pop no pop).elim

/-- Bald has no tracker if no group can need a second pass. -/
theorem untracked : Follows fun _ g => g = .Inactive where
  visit := by rintro n g v rfl _; exact ⟨_, rfl, rfl⟩
  member := by rintro n g t i v r rfl _ _; exact ⟨_, rfl, rfl⟩
  still := by rintro n g g' t i v r rfl run; exact ⟨0, (AppendRows.ok_inj run).symm⟩

theorem calm {u : Waiting} (h : ScanTurn.Held order u [turn]) :
    Calm members ScanWitness.names none () () nothing raise archives [] named units place (fun _ => True) (Visits (fun g => ∃ _ : Nat, g = .Inactive) .Inactive u) where
  toQuiet := quiet untracked (n0 := 0) rfl h
  open_ := by
    rintro t s told live w v k i _ (⟨rfl, rfl⟩ | ⟨_, plain, _⟩ | ⟨no, _⟩) _ pop skips
    · exact (ScanDrop.inactive_skips rfl skips).elim
    · obtain ⟨_, e⟩ := plain.2.2
      exact (ScanDrop.inactive_skips e skips).elim
    · exact (empty_pop no pop).elim
end PairWitness
