import GroupSteps
import LoopWalk

/-! The loops of `GroupPasses`. As long as no group is read again it only lists the symbols of the members that it reads, with the
number of events of named files before each. `settled` makes the notes that the list stands for, in that order. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_group_passes
open bald_resolve_extract_pipeline.bald_resolve_group_growing
namespace GroupNotes
open GroupTrack (Notes)
open LoopWalk
open bald_resolve_extract_pipeline.bald_resolve_scan_order (Visit)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- One symbol, with the visit in which its file is read. -/
abbrev Rec := Visit × Slice Std.U8 × deferred.Replayed
abbrev Eager := Visit × EagerName × Kind
def Eager.rec (e : Eager) : Rec := (e.1, e.2.1.bytes, .Eager e.2.2)

def replays : List Rec → GroupPasses → Result GroupPasses
  | [], g => ok g
  | r :: rs, g => do let g ← deferred.GroupPasses.replay_event g r.1 r.2.1 r.2.2; replays rs g

theorem replays_append (a b : List Rec) : ∀ g, replays (σ := σ) (a ++ b) g = (replays a g >>= replays b) := by
  induction a with
  | nil => intro g; simp [replays]
  | cons r a ih =>
    intro g
    simp only [List.cons_append, replays, ih, bind_tc_eq, Std.bind_assoc]

/-- The notes that symbols lead to, one after the other. -/
inductive Runs (num : List Std.U8 → Nat) : List Rec → Notes → Notes → Prop
  | nil {s} : Runs num [] s s
  | cons {r rs s es s'} : Replays r.2.2 (num r.2.1.val) es → Runs num rs (noted s r.1 es) s' → Runs num (r :: rs) s s'

theorem replays_exact {num : List Std.U8 → Nat} (inj : ∀ a b, num a = num b → a = b) (rs : List Rec) : ∀ {g : GroupPasses} {s : Notes}, Holds num g s →
    ∃ g' s', replays (σ := σ) rs g = ok g' ∧ Same g g' ∧ Runs num rs s s' ∧ Holds num g' s' := by
  induction rs with
  | nil => exact fun h => ⟨_, _, rfl, ⟨rfl, rfl, rfl⟩, .nil, h⟩
  | cons r rs ih =>
    intro g s h
    obtain ⟨g1, run1, ⟨a1, b1, c1⟩, es, lead, h1⟩ := replay_exact (σ := σ) inj h r.2.1 r.2.2 r.1
    obtain ⟨g2, s2, run2, ⟨a2, b2, c2⟩, runs, h2⟩ := ih h1
    exact ⟨g2, s2, (Straight.pass run1 _).trans run2, ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩, .cons lead runs, h2⟩
#print axioms replays_exact

/-! ### The order of visits -/
def place (v : Visit) : Nat := v.rank.val * 2^64 + v.pass.val * 2^32 + v.archive.val

theorem cmp_exact (a b : Visit) : bald_resolve_scan_order.Visit.Insts.CoreCmpOrd.cmp a b = ok (compare (place a) (place b)) := by
  obtain ⟨r, p, s⟩ := a; obtain ⟨r', p', s'⟩ := b
  have h1 : p.val < 2^32 := by scalar_tac
  have h2 : p'.val < 2^32 := by scalar_tac
  have h3 : s.val < 2^32 := by scalar_tac
  have h4 : s'.val < 2^32 := by scalar_tac
  have e (x y : Std.U32) : core.cmp.impls.OrdU32.cmp x y = compare x.val y.val := rfl
  unfold bald_resolve_scan_order.Visit.Insts.CoreCmpOrd.cmp place
  simp only [lift, bind_ok, e]
  cases c : compare r.val r'.val with
  | lt => rw [Nat.compare_eq_lt] at c; exact congrArg ok (Nat.compare_eq_lt.mpr (by omega)).symm
  | gt => rw [Nat.compare_eq_gt] at c; exact congrArg ok (Nat.compare_eq_gt.mpr (by omega)).symm
  | eq =>
    rw [Nat.compare_eq_eq] at c
    simp only [c]
    cases d : compare p.val p'.val with
    | lt => rw [Nat.compare_eq_lt] at d; exact congrArg ok (Nat.compare_eq_lt.mpr (by omega)).symm
    | gt => rw [Nat.compare_eq_gt] at d; exact congrArg ok (Nat.compare_eq_gt.mpr (by omega)).symm
    | eq =>
      rw [Nat.compare_eq_eq] at d
      simp only [d]
      rcases Nat.lt_trichotomy s.val s'.val with h | h | h
      · rw [Nat.compare_eq_lt.mpr h]; exact congrArg ok (Nat.compare_eq_lt.mpr (by omega)).symm
      · rw [Nat.compare_eq_eq.mpr h]; exact congrArg ok (Nat.compare_eq_eq.mpr (by omega)).symm
      · rw [Nat.compare_eq_gt.mpr h]; exact congrArg ok (Nat.compare_eq_gt.mpr (by omega)).symm

theorem le_exact (a b : Visit) : core.cmp.PartialOrd.le.trait_default bald_resolve_scan_order.Visit.Insts.CoreCmpPartialOrdVisit a b = ok (decide (place a ≤ place b)) := by
  have h : bald_resolve_scan_order.Visit.Insts.CoreCmpPartialOrdVisit.partial_cmp a b = ok (some (compare (place a) (place b))) := (Straight.pass (cmp_exact a b) _).trans rfl
  simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default, core.cmp.PartialOrd.le_body, h, bind_tc_ok, Option.some.injEq, Nat.compare_eq_lt, Nat.compare_eq_eq]
  exact congrArg ok (decide_eq_decide.mpr Nat.le_iff_lt_or_eq.symm)

theorem gt_exact (a b : Visit) : core.cmp.PartialOrd.gt.trait_default bald_resolve_scan_order.Visit.Insts.CoreCmpPartialOrdVisit a b = ok (decide (place b < place a)) := by
  have h : bald_resolve_scan_order.Visit.Insts.CoreCmpPartialOrdVisit.partial_cmp a b = ok (some (compare (place a) (place b))) := (Straight.pass (cmp_exact a b) _).trans rfl
  simp only [core.cmp.PartialOrd.gt.trait_default, core.cmp.PartialOrd.gt.default, core.cmp.PartialOrd.gt_body, h, bind_tc_ok, Option.some.injEq, Nat.compare_eq_gt]

/-! ### A symbol changes only the flags and the passes -/
/-- `g` with other lists. -/
def put (g : GroupPasses) (e : alloc.vec.Vec Eager) (i : Std.Usize) (d : Option deferred.Deferred) : GroupPasses := { g with eager := e, read := i, deferred := d }

theorem bind_map {α β γ : Type} (r : Result α) (f : α → Result β) (h : β → Result γ) (k : α → Result γ) (e : ∀ a, f a >>= h = k a) : (r >>= f) >>= h = r >>= k := by
  simp only [bind_tc_eq, Std.bind_assoc] at e ⊢
  exact congrArg (Std.bind r) (funext e)

theorem event_put (g : GroupPasses) (v : Visit) (n : Slice Std.U8) (r : deferred.Replayed) (e i d) :
    deferred.GroupPasses.replay_event (σ := σ) (put g e i d) v n r = deferred.GroupPasses.replay_event g v n r >>= fun g' => ok (put g' e i d) := by
  unfold deferred.GroupPasses.replay_event
  symm
  refine bind_map _ _ _ _ fun ⟨x, back⟩ => ?_
  refine bind_map _ _ _ _ fun ⟨f, back'⟩ => ?_
  refine bind_map _ _ _ _ fun ⟨w, b⟩ => ?_
  cases b
  · exact Straight.pass rfl _
  · refine bind_map _ _ _ _ fun p => ?_
    refine bind_map _ _ _ _ fun ⟨_, c⟩ => ?_
    exact Straight.pass rfl _

theorem event_same {g g' : GroupPasses} {v : Visit} {n : Slice Std.U8} {r : deferred.Replayed} (run : deferred.GroupPasses.replay_event (σ := σ) g v n r = ok g') : Same g g' := by
  have h := event_put (σ := σ) g v n r g.eager g.read g.deferred
  rw [run, Straight.pass rfl] at h
  have : g' = put g' g.eager g.read g.deferred := by
    exact ParseRun.same (run.symm.trans h)
  rw [this]; exact ⟨rfl, rfl, rfl⟩

theorem replays_put (rs : List Rec) (e i d) : ∀ g : GroupPasses, replays (σ := σ) rs (put g e i d) = replays rs g >>= fun g' => ok (put g' e i d) := by
  induction rs with
  | nil => intro g; simp [replays]
  | cons r rs ih =>
    intro g
    simp only [replays]
    rw [event_put]
    refine (bind_map _ _ _ _ fun g1 => ?_).trans (bind_map _ _ _ _ fun g1 => rfl).symm
    exact (Straight.pass rfl _).trans (ih g1)

theorem replays_same {rs : List Rec} : ∀ {g g' : GroupPasses}, replays (σ := σ) rs g = ok g' → Same g g' := by
  induction rs with
  | nil => intro g g' h; cases ParseRun.same h; exact ⟨rfl, rfl, rfl⟩
  | cons r rs ih =>
    intro g g' h
    obtain ⟨g1, h1, h2⟩ := ParseRun.bind_ok.mp h
    obtain ⟨a, b, c⟩ := event_same h1
    obtain ⟨a', b', c'⟩ := ih h2
    exact ⟨a'.trans a, b'.trans b, c'.trans c⟩
#print axioms replays_put

/-! ### Reading named files -/
/-- The symbols of named files from the `r`th to the `f`th. -/
def part (E : alloc.vec.Vec Eager) (r f : Nat) : List Rec := ((E.val.drop r).take (f - r)).map Eager.rec

theorem part_none (E : alloc.vec.Vec Eager) {r f : Nat} (h : f ≤ r) : part E r f = [] := by simp [part, Nat.sub_eq_zero_of_le h]
theorem part_step (E : alloc.vec.Vec Eager) {r f : Nat} (h : r < f) (l : r < E.val.length) : part E r f = Eager.rec E.val[r] :: part E (r + 1) f := by
  unfold part
  rw [List.drop_eq_getElem_cons l, show f - r = (f - (r + 1)) + 1 by omega, List.take_succ_cons, List.map_cons]
theorem part_join (E : alloc.vec.Vec Eager) {a b c : Nat} (h : a ≤ b) (k : b ≤ c) : part E a b ++ part E b c = part E a c := by
  unfold part
  rw [← List.map_append, show E.val.drop b = (E.val.drop a).drop (b - a) by rw [List.drop_drop]; congr 1; omega, show c - a = (b - a) + (c - b) by omega, List.take_add]

theorem vec_at {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  split
  · rename_i no; have := no.symm.trans (List.getElem?_eq_getElem h); simp at this
  · rename_i y eq; exact congrArg ok (Option.some.inj (eq.symm.trans (List.getElem?_eq_getElem h)))

/-- The next symbol of a named file is replayed. What is left to replay then starts behind it. -/
theorem part_next {E : alloc.vec.Vec Eager} {f : Nat} {g g' : GroupPasses} (lt : g.read.val < f) (l : f ≤ E.val.length) (run : replays (σ := σ) (part E g.read.val f) g = ok g') :
    ∃ g1 i, deferred.GroupPasses.replay_event g (E.val[g.read.val]).1 (E.val[g.read.val]).2.1.bytes (.Eager (E.val[g.read.val]).2.2) = ok g1 ∧ Same g g1 ∧ (g.read + 1#usize = ok i ∧ g.read.wrapping_add 1#usize = i) ∧ i.val = g.read.val + 1 ∧
      replays (part E i.val f) { g1 with read := i } = ok { g' with read := i } := by
  rw [part_step E lt (by omega)] at run
  obtain ⟨g1, run1, rest⟩ := ParseRun.bind_ok.mp run
  have same := event_same run1
  obtain ⟨i, hi, wi, vi⟩ := Straight.plusSize g.read 1#usize (by have := E.slice.property; have : E.val.length ≤ Std.Usize.max := this; have : (1#usize : Std.Usize).val = 1 := rfl; omega)
  have vi' : i.val = g.read.val + 1 := vi
  refine ⟨g1, i, run1, same, ⟨hi, wi⟩, vi', ?_⟩
  have h := replays_put (σ := σ) (part E i.val f) g1.eager i g1.deferred g1
  rw [vi', rest, Straight.pass rfl] at h
  obtain ⟨a, b, c⟩ := replays_same rest
  rw [vi']
  refine h.trans (congrArg ok ?_)
  rw [← a, ← c]; rfl

/-- `consume_eager` replays the symbols of named files up to its bound. -/
theorem consume_exact {E : alloc.vec.Vec Eager} {f : Std.Usize} (l : f.val ≤ E.val.length) : ∀ {g g' : GroupPasses}, g.eager = E → g.read.val ≤ f.val →
    replays (σ := σ) (part E g.read.val f.val) g = ok g' → deferred.GroupPasses.consume_eager g f = ok { g' with read := f } := by
  have key : ∀ (n : Nat) (g g' : GroupPasses), f.val - g.read.val = n → g.eager = E → g.read.val ≤ f.val → replays (σ := σ) (part E g.read.val f.val) g = ok g' →
      deferred.GroupPasses.consume_eager_loop g.flags g.eager g.read g.changed g.deferred f = ok (g'.flags, g'.eager, f, g'.changed, g'.deferred) := by
    intro n
    induction n with
    | zero =>
      intro g g' en ee le run
      have same : g.read = f := UScalar.eq_of_val_eq (by omega)
      rw [part_none E (by omega)] at run
      cases ParseRun.same run
      unfold deferred.GroupPasses.consume_eager_loop
      rw [unroll]
      refine (Straight.pass (x := .done (g.flags, g.eager, g.read, g.changed, g.deferred)) ?_ _).trans (by rw [same])
      exact ite_eq_right (by rw [same]; exact Nat.lt_irrefl _)
    | succ n ih =>
      intro g g' en ee le run
      obtain ⟨g1, i, run1, ⟨a, b, c⟩, next, vi, rest⟩ := part_next (by omega) l run
      have again := ih { g1 with read := i } _ (by show _ - i.val = _; omega) (a.trans ee) (by show i.val ≤ _; omega) rest
      unfold deferred.GroupPasses.consume_eager_loop at again ⊢
      rw [unroll]
      refine (Straight.pass (x := .cont (g1.flags, g1.eager, i, g1.changed, g1.deferred)) ?_ _).trans ?_
      swap; · exact again
      subst ee
      refine (ite_eq_left (show g.read.val < f.val by omega)).trans ?_
      refine (Straight.pass (vec_at (by omega)) _).trans ?_
      refine (Straight.pass (x := g1) run1 _).trans ?_
      refine (Straight.pass (x := i) (by rw [b]; first | exact next.1 | exact congrArg ok next.2) _).trans rfl
  intro g g' ee le run
  exact (Straight.pass (key _ g g' rfl ee le run) _).trans rfl

/-- `note` and `replay_event` do the same with the symbol of a named file. -/
theorem note_replay (g : GroupPasses) (v : Visit) (n : Slice Std.U8) (e : Kind) : g.note (σ := σ) v n e = deferred.GroupPasses.replay_event g v n (.Eager e) := by
  unfold GroupPasses.note deferred.GroupPasses.replay_event
  obtain ⟨x, put, h1, h2, -⟩ := entry_exact (σ := σ) g.flags n
  refine (Straight.pass h1 _).trans (Eq.symm ((Straight.pass h1 _).trans (Eq.symm ?_)))
  refine (Straight.pass h2 _).trans (Eq.symm ((Straight.pass h2 _).trans (Eq.symm ?_)))
  refine (Straight.pass (note_result e _) _).trans (Eq.symm ?_)
  refine (Straight.pass (x := ((result (look g.flags n.val) e).2, (result (look g.flags n.val) e).1)) ?_ _).trans rfl
  exact (Straight.pass (note_result e _) _).trans rfl

/-- The files that are read by the visit `v` are those before the `f`th. -/
def Upto (E : alloc.vec.Vec Eager) (v : Visit) (r f : Nat) : Prop := (∀ k (h : k < E.val.length), r ≤ k → k < f → place (E.val[k]).1 ≤ place v) ∧ ∀ h : f < E.val.length, place v < place (E.val[f]).1

/-- `allows` notes the symbols of the named files up to its visit. -/
theorem allows_loop_exact {E : alloc.vec.Vec Eager} {v : Visit} {f : Std.Usize} (l : f.val ≤ E.val.length) : ∀ (n : Nat) {g g' : GroupPasses}, f.val - g.read.val = n → g.eager = E → g.read.val ≤ f.val → Upto E v g.read.val f.val →
    replays (σ := σ) (part E g.read.val f.val) g = ok g' → GroupPasses.allows_loop g v = ok (g'.flags, g'.eager, f, g'.changed, g'.deferred) := by
  have get (g : GroupPasses) (ee : g.eager = E) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Eager) g.eager.deref g.read = ok E.val[g.read.val]? := by
    rw [ee]; exact congrArg ok (by simp [alloc.vec.Vec.deref])
  intro n
  induction n with
  | zero =>
    intro g g' en ee le up run
    have same : g.read = f := UScalar.eq_of_val_eq (by omega)
    rw [part_none E (by omega)] at run
    cases ParseRun.same run
    unfold GroupPasses.allows_loop
    rw [unroll]
    refine (Straight.pass (x := .done (g.flags, g.eager, g.read, g.changed, g.deferred)) ?_ _).trans (by rw [same])
    refine (Straight.pass (get g ee) _).trans ?_
    by_cases h : g.read.val < E.val.length
    · rw [List.getElem?_eq_getElem h]
      refine (Straight.pass (gt_exact _ _) _).trans (ite_eq_left (decide_eq_true ?_))
      have at_ : ∀ k, k = f.val → ∀ h : k < E.val.length, place v < place (E.val[k]).1 := by rintro _ rfl h; exact up.2 h
      exact at_ _ (by omega) h
    · rw [List.getElem?_eq_none (by omega)]
  | succ n ih =>
    intro g g' en ee le up run
    obtain ⟨g1, i, run1, ⟨a, b, c⟩, next, vi, rest⟩ := part_next (by omega) l run
    have again := ih (g := { g1 with read := i }) (by show _ - i.val = _; omega) (a.trans ee) (by show i.val ≤ _; omega) ⟨fun k h r => up.1 k h (by have : i.val ≤ k := r; omega), up.2⟩ rest
    unfold GroupPasses.allows_loop at again ⊢
    rw [unroll]
    refine (Straight.pass (x := .cont { g1 with read := i }) ?_ _).trans ?_
    swap; · exact again
    refine (Straight.pass (get g ee) _).trans ?_
    rw [List.getElem?_eq_getElem (by omega)]
    refine (Straight.pass (gt_exact _ _) _).trans ((ite_eq_right ?_).trans ?_)
    · have := up.1 g.read.val (by omega) (Nat.le_refl _) (by omega)
      exact fun h => Nat.not_lt.mpr this (of_decide_eq_true h)
    · refine (Straight.pass ((note_replay g _ _ _).trans run1) _).trans ?_
      exact (Straight.pass (x := i) (by rw [b]; first | exact next.1 | exact congrArg ok next.2) _).trans rfl
#print axioms consume_exact
#print axioms allows_loop_exact
end GroupNotes
