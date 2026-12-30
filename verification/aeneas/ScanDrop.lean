import ScanWait
import ScanScript

/-! Whether a reference has its turn: `has_turn`, for a reference to a definition of any kind.
A reference to a loaded member is dropped, and so is one to a name that the scan has just
defined in this visit, or that this archive defined before. -/
open Aeneas Aeneas.Std Result
open bald_resolve_extract_pipeline bald_resolve_extract_waiting.scan
open ScanVisits PartialLoop ScanWait
set_option linter.unusedSimpArgs false
namespace ScanDrop
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Chosen := bald_resolve_extract_chosen.Chosen (σ := σ)
abbrev Scan := bald_resolve_extract_drain.Scan (σ := σ)

/-- Only the trackers and the visit differ. -/
def Kept (c d : Chosen (σ := σ)) : Prop := ∃ w g v, d = { c with map_walk := w, group_passes := g, visit := v }

theorem over_exact {t : bald_resolve_lazy_table.LazyTable} {c c' : Chosen (σ := σ)} {passed passed'} {k : Std.U128}
    (hw : ScanScript.Plain c.map_walk) (run : bald_resolve_extract_drain.pass_over t c passed k = ok (c',passed')) :
    ∃ w g, c' = { c with map_walk := w, group_passes := g } ∧ ScanScript.Plain w := by
  unfold bald_resolve_extract_drain.pass_over at run
  obtain ⟨⟨w,g,p⟩,h1,run⟩ := bound run
  cases ok_inj run
  refine ⟨w,g,rfl,?_⟩
  unfold bald_resolve_extract_drain.pass_over_loop at h1
  refine Gives.loops (fun x => ScanScript.Plain x.2.1) (post := fun y => ScanScript.Plain y.1) ?_ hw _ h1
  rintro ⟨p,w,g⟩ hw r step
  dsimp only at hw step
  unfold bald_resolve_extract_drain.pass_over_loop.body at step
  obtain ⟨o,_,step⟩ := bound step
  cases o with
  | none => cases ok_inj step; exact hw
  | some key =>
    dsimp only at step
    split at step
    · obtain ⟨_,_,step⟩ := bound step
      obtain ⟨_,_,step⟩ := bound step
      obtain ⟨⟨_,_⟩,h2,step⟩ := bound step
      obtain ⟨⟨_,_⟩,_,step⟩ := bound step
      cases ok_inj step
      dsimp only
      rw [(ScanScript.visit_plain hw h2).2]; exact hw
    · cases ok_inj step; exact hw

/-- `GroupPasses` skips this visit. `has_turn` asks it after the visits that it passes over. -/
def Skips (t : bald_resolve_lazy_table.LazyTable) (c : Chosen (σ := σ)) (passed : alloc.collections.btree.set.BTreeSet Std.U128 alloc.alloc.Global) (v : Visit) (s : Std.U32) : Prop :=
  ∃ k c' passed' g, bald_resolve_scan_order.Visit.sweep_key v s = ok k ∧ bald_resolve_extract_drain.pass_over t c passed k = ok (c',passed') ∧
    bald_resolve_group_passes.tracking.GroupTracking.allows c'.group_passes v = ok (false,g)

/-- A tracker that isn't active stays so when the scan passes over visits. -/
theorem inactive_over {t : bald_resolve_lazy_table.LazyTable} {c c' : Chosen (σ := σ)} {passed passed'} {k : Std.U128} (h : c.group_passes = .Inactive)
    (over : bald_resolve_extract_drain.pass_over t c passed k = ok (c',passed')) : c'.group_passes = .Inactive := by
  unfold bald_resolve_extract_drain.pass_over at over
  obtain ⟨⟨w,g1,p⟩,h1,over⟩ := bound over
  cases ok_inj over
  unfold bald_resolve_extract_drain.pass_over_loop at h1
  refine Gives.loops (fun x => x.2.2 = .Inactive) (post := fun y => y.2.1 = .Inactive) ?_ h _ h1
  rintro ⟨p,w,g⟩ hg r step
  dsimp only at hg step
  subst hg
  unfold bald_resolve_extract_drain.pass_over_loop.body at step
  obtain ⟨o,_,step⟩ := bound step
  cases o with
  | none => cases ok_inj step; rfl
  | some key =>
    dsimp only at step
    split at step
    · obtain ⟨_,_,step⟩ := bound step
      obtain ⟨_,_,step⟩ := bound step
      obtain ⟨_,_,step⟩ := bound step
      obtain ⟨⟨_,g'⟩,h4,step⟩ := bound step
      cases ok_inj (show ok (true,_) = ok (_,g') from h4)
      cases ok_inj step; rfl
    · cases ok_inj step; rfl

/-- Then it skips nothing. Bald has such a tracker if no group can need a second pass. -/
theorem inactive_skips {t : bald_resolve_lazy_table.LazyTable} {c : Chosen (σ := σ)} {passed} {v : Visit} {s : Std.U32} (h : c.group_passes = .Inactive) : ¬Skips t c passed v s := by
  rintro ⟨k,c',passed',g,_,over,allow⟩
  rw [inactive_over h over] at allow
  cases ok_inj (show ok (true,_) = ok (false,g) from allow)

theorem visit_ne {u v : Visit} {b : Bool}
    (h : core.cmp.PartialEq.ne.trait_default bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialEqVisit u v = ok b) :
    b = true ↔ u ≠ v := by
  obtain ⟨a,p,r⟩ := u
  obtain ⟨a',p',r'⟩ := v
  have h : (do let e ← bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialEqVisit.eq ⟨a,p,r⟩ ⟨a',p',r'⟩; ok (!e)) = ok b := h
  obtain ⟨e,h1,h⟩ := bound h
  cases ok_inj h
  unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialEqVisit.eq at h1
  dsimp only at h1
  simp only [ne_eq,bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.mk.injEq]
  split at h1
  · split at h1
    · cases ok_inj h1; simp [*]
    · cases ok_inj h1; simp [*]
  · cases ok_inj h1; simp [*]

/-- The archive has already defined this name. -/
def Walked (t : bald_resolve_lazy_table.LazyTable) (c : Chosen (σ := σ)) (q : Entry) (target : Std.Usize) (b : Bool) : Prop :=
  ∃ twice, q.entry.dup = ok twice ∧ if twice then ∃ key start, q.entry.key = ok key ∧ t.order.archive_start target = ok start ∧
    std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket (Std.Usize × Std.Usize))
      (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize) c.walked (key,start) = ok b else b = false

/-- A reference to a definition of any kind has its turn. The names of the visit are those that the members define which it has loaded. -/
theorem turn_plain {M : Type} (inst : core.ops.function.Fn M Std.Usize (Option Rows))
    {t : bald_resolve_lazy_table.LazyTable} {c : Chosen (σ := σ)} {members : M} {queue causes} {live : Slice Bool} {definitions} {scan : Scan (σ := σ)}
    {v : Visit} {s : Std.U32} {i : Std.Usize} {b c' queue' scan'} {q : Entry} (at_ : queue.val[i.val]? = some q) (plain : q.upgrade_common = false)
    (hw : ScanScript.Plain c.map_walk)
    (run : bald_resolve_extract_drain.has_turn inst t c members (queue,causes,live) definitions scan (v,s,i) = ok (b,c',queue',scan')) :
    queue' = queue ∧ Kept c c' ∧ ScanScript.Plain c'.map_walk ∧ (b = true → c'.visit = v) ∧
      ((Skips t c scan.passed v s ∧ b = false ∧ scan'.pending = scan.pending ∧ scan'.defined = scan.defined) ∨ ∃ target, q.target = ok target ∧
      ((live.val[target.val]? = some true ∧ b = false ∧ scan.pending.discard_current target = ok scan'.pending ∧ scan'.visited = scan.visited ∧ scan'.defined = scan.defined) ∨
       (live.val[target.val]? = some false ∧ scan'.pending = scan.pending ∧ scan'.visited = v ∧
        (scan.visited = v → scan'.defined = scan.defined) ∧ (scan.visited ≠ v → bald_resolve_lazy_buffers.seen.DefinitionSet.clear scan.defined = ok scan'.defined) ∧
        ∃ key known, q.entry.key = ok key ∧ bald_resolve_lazy_buffers.seen.DefinitionSet.contains scan'.defined key = ok known ∧
          (known = true → b = false) ∧ (known = false → Walked t c q target (!b))))) := by
  unfold bald_resolve_extract_drain.has_turn at run
  simp only [uncurry] at run
  obtain ⟨k,h0,run⟩ := bound run
  obtain ⟨⟨c1,passed⟩,h1,run⟩ := bound run
  obtain ⟨w1,g1,rfl,hw1⟩ := over_exact hw h1
  obtain ⟨⟨growth,w2⟩,h2,run⟩ := bound run
  obtain ⟨still,rfl⟩ := ScanScript.visit_plain hw1 h2
  have hw2 := hw1
  obtain ⟨⟨allowed,g2⟩,h3,run⟩ := bound run
  cases allowed with
  | false =>
    subst still
    simp only [Bool.false_eq_true,not_false_eq_true,ite_true,ite_false] at run
    cases ok_inj run
    exact ⟨rfl,⟨w2,g2,_,rfl⟩,hw2,fun h => (by cases h),.inl ⟨⟨_,_,_,_,h0,h1,h3⟩,rfl,rfl,rfl⟩⟩
  | true =>
  simp only [ite_true] at run
  obtain ⟨q',h4,run⟩ := bound run
  cases Option.some.inj ((index_found h4).symm.trans at_)
  obtain ⟨target,h5,run⟩ := bound run
  obtain ⟨loaded,h6,run⟩ := bound run
  have flag := index_found h6
  cases loaded with
  | true =>
    obtain ⟨w,h7,run⟩ := bound run
    cases ok_inj run
    exact ⟨rfl,⟨w2,g2,_,rfl⟩,hw2,fun h => (by cases h),.inr ⟨target,h5,.inl ⟨flag,rfl,h7,rfl,rfl⟩⟩⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨w3,h7,run⟩ := bound run
    have hw3 := ScanScript.advance_plain _ hw2 h7
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨⟨allows_,w4⟩,h8,run⟩ := bound run
    have ⟨yes,same_⟩ := ScanScript.allows_plain hw3 h8
    have hw4 : ScanScript.Plain w4 := same_ ▸ hw3
    subst yes
    simp only [uncurry,ite_true] at run
    obtain ⟨other,h9,run⟩ := bound run
    obtain ⟨⟨seen,names⟩,h10,run⟩ := bound run
    obtain ⟨order,h11,run⟩ := bound run
    cases ok_inj (show ok t.order = ok order from h11)
    obtain ⟨key,h12,run⟩ := bound run
    simp only [plain,Bool.false_eq_true,ite_false] at run
    obtain ⟨known,h13,run⟩ := bound run
    obtain ⟨taken,h14,run⟩ := bound run
    have names_ : seen = v ∧ (scan.visited = v → names = scan.defined) ∧
        (scan.visited ≠ v → bald_resolve_lazy_buffers.seen.DefinitionSet.clear scan.defined = ok names) := by
      have ne := visit_ne h9
      cases other with
      | false =>
        have e : scan.visited = v := Classical.byContradiction fun no => by cases ne.mpr no
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_inj h10)
        exact ⟨e,fun _ => rfl,fun no => absurd e no⟩
      | true =>
        have e := ne.mp rfl
        obtain ⟨_,h15,h10⟩ := bound h10
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_inj h10)
        exact ⟨rfl,fun yes => absurd yes e,fun _ => h15⟩
    obtain ⟨rfl,names_⟩ := names_
    have verdict : (known = true → taken = false) ∧ (known = false → Walked t c q target (!taken)) := by
      cases known with
      | true => cases ok_inj h14; exact ⟨fun _ => rfl,fun h => (by cases h)⟩
      | false =>
        refine ⟨fun h => (by cases h),fun _ => ?_⟩
        simp only [Bool.false_eq_true,ite_false] at h14
        obtain ⟨twice,h15,h14⟩ := bound h14
        obtain ⟨before,h16,h14⟩ := bound h14
        have e : taken = !before := by simpa using (ok_inj h14).symm
        rw [e,Bool.not_not]
        refine ⟨twice,h15,?_⟩
        cases twice with
        | false => simpa using (ok_inj h16).symm
        | true =>
          obtain ⟨start,h17,h16⟩ := bound h16
          exact ⟨key,start,h12,h17,h16⟩
    cases taken with
    | true =>
      cases ok_inj run
      exact ⟨rfl,⟨w4,g2,seen,rfl⟩,hw4,fun _ => rfl,.inr ⟨target,h5,.inr ⟨flag,rfl,rfl,names_.1,names_.2,key,known,h12,h13,verdict⟩⟩⟩
    | false =>
      cases ok_inj run
      exact ⟨rfl,⟨w4,g2,_,rfl⟩,hw4,fun h => (by cases h),.inr ⟨target,h5,.inr ⟨flag,rfl,rfl,names_.1,names_.2,key,known,h12,h13,verdict⟩⟩⟩

/-- `has_turn` asks `GroupPasses` about the visits that it passes over, then about its own, and changes nothing else in the notes. -/
theorem turn_passes {M : Type} (inst : core.ops.function.Fn M Std.Usize (Option Rows))
    {t : bald_resolve_lazy_table.LazyTable} {c : Chosen (σ := σ)} {members : M} {queue causes} {live : Slice Bool} {definitions} {scan : Scan (σ := σ)}
    {v : Visit} {s : Std.U32} {i : Std.Usize} {b c' queue' scan'} {q : Entry} (at_ : queue.val[i.val]? = some q) (plain : q.upgrade_common = false) (hw : ScanScript.Plain c.map_walk)
    (run : bald_resolve_extract_drain.has_turn inst t c members (queue,causes,live) definitions scan (v,s,i) = ok (b,c',queue',scan')) :
    ∃ k c1 passed allowed, bald_resolve_scan_order.Visit.sweep_key v s = ok k ∧ bald_resolve_extract_drain.pass_over t c scan.passed k = ok (c1,passed) ∧
      bald_resolve_group_passes.tracking.GroupTracking.allows c1.group_passes v = ok (allowed,c'.group_passes) ∧ (b = true → allowed = true) := by
  unfold bald_resolve_extract_drain.has_turn at run
  simp only [uncurry] at run
  obtain ⟨k,h0,run⟩ := bound run
  obtain ⟨⟨c1,passed⟩,h1,run⟩ := bound run
  obtain ⟨w1,g1,rfl,hw1⟩ := over_exact hw h1
  obtain ⟨⟨growth,w2⟩,h2,run⟩ := bound run
  obtain ⟨still,rfl⟩ := ScanScript.visit_plain hw1 h2
  obtain ⟨⟨allowed,g2⟩,h3,run⟩ := bound run
  refine ⟨_,_,_,allowed,h0,h1,?_⟩
  cases allowed with
  | false =>
    subst still
    simp only [Bool.false_eq_true,not_false_eq_true,ite_true,ite_false] at run
    cases ok_inj run
    exact ⟨h3,fun h => by cases h⟩
  | true =>
    refine ⟨?_,fun _ => rfl⟩
    suffices c'.group_passes = g2 by rw [this]; exact h3
    simp only [ite_true] at run
    obtain ⟨q',h4,run⟩ := bound run
    cases Option.some.inj ((index_found h4).symm.trans at_)
    obtain ⟨target,_,run⟩ := bound run
    obtain ⟨loaded,_,run⟩ := bound run
    cases loaded with
    | true =>
      obtain ⟨w,_,run⟩ := bound run
      cases ok_inj run; rfl
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run
      obtain ⟨w3,_,run⟩ := bound run
      obtain ⟨_,_,run⟩ := bound run
      obtain ⟨_,_,run⟩ := bound run
      obtain ⟨⟨allows_,w4⟩,_,run⟩ := bound run
      cases allows_ with
      | false =>
        simp only [uncurry,Bool.false_eq_true,ite_false] at run
        cases ok_inj run; rfl
      | true =>
        simp only [uncurry,ite_true] at run
        obtain ⟨_,_,run⟩ := bound run
        obtain ⟨⟨_,_⟩,_,run⟩ := bound run
        obtain ⟨_,_,run⟩ := bound run
        obtain ⟨_,_,run⟩ := bound run
        simp only [plain,Bool.false_eq_true,ite_false] at run
        obtain ⟨_,_,run⟩ := bound run
        obtain ⟨taken,_,run⟩ := bound run
        cases taken <;> (cases ok_inj run; rfl)

#print axioms turn_plain
#print axioms turn_passes

end ScanDrop
