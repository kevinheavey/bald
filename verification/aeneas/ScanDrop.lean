import ScanWait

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
abbrev Tracking := bald_resolve_group_passes.tracking.GroupTracking (σ := σ)
abbrev Walk := bald_resolve_map_walk.MapWalk (σ := σ)

/-- States of the two trackers in which no pass over a group is skipped and no linker script keeps a reference
from its member. The scan's own calls lead from one such state to the next. -/
structure Open (M : Type) (group : Tracking (σ := σ) → Prop) (walk : Walk (σ := σ) → Prop) : Prop where
  allows : ∀ g v b g', group g → bald_resolve_group_passes.tracking.GroupTracking.allows g v = ok (b,g') → b = true ∧ group g'
  visit : ∀ w (t : bald_resolve_lazy_table.LazyTable) v b w', walk w → bald_resolve_map_walk.MapWalk.script_visit w t v = ok (b,w') → walk w'
  advance : ∀ (inst : core.ops.function.Fn M Std.Usize (Option Rows)) w t m x r w', walk w →
    bald_resolve_map_walk.MapWalk.advance inst w t m x r = ok w' → walk w'
  script : ∀ w t q r b w', walk w → bald_resolve_map_walk.MapWalk.script_allows w t q r = ok (b,w') → b = true ∧ walk w'

/-- Only the trackers and the visit differ. -/
def Kept (c d : Chosen (σ := σ)) : Prop := ∃ w g v, d = { c with map_walk := w, group_passes := g, visit := v }

theorem over_exact {M : Type} {group walk} (free : Open (σ := σ) M group walk) {t : bald_resolve_lazy_table.LazyTable} {c c' : Chosen (σ := σ)} {passed passed'} {k : Std.U128}
    (hg : group c.group_passes) (hw : walk c.map_walk) (run : bald_resolve_extract_drain.pass_over t c passed k = ok (c',passed')) :
    ∃ w g, c' = { c with map_walk := w, group_passes := g } ∧ group g ∧ walk w := by
  unfold bald_resolve_extract_drain.pass_over at run
  obtain ⟨⟨w,g,p⟩,h1,run⟩ := bound run
  cases ok_inj run
  refine ⟨w,g,rfl,?_⟩
  unfold bald_resolve_extract_drain.pass_over_loop at h1
  refine Gives.loops (fun x => group x.2.2 ∧ walk x.2.1) (post := fun y => group y.2.1 ∧ walk y.1) ?_ ⟨hg,hw⟩ _ h1
  rintro ⟨p,w,g⟩ ⟨hg,hw⟩ r step
  dsimp only at hg hw step
  unfold bald_resolve_extract_drain.pass_over_loop.body at step
  obtain ⟨o,_,step⟩ := bound step
  cases o with
  | none => cases ok_inj step; exact ⟨hg,hw⟩
  | some key =>
    dsimp only at step
    split at step
    · obtain ⟨_,_,step⟩ := bound step
      obtain ⟨_,_,step⟩ := bound step
      obtain ⟨⟨_,_⟩,h2,step⟩ := bound step
      obtain ⟨⟨_,_⟩,h3,step⟩ := bound step
      cases ok_inj step
      exact ⟨(free.allows _ _ _ _ hg h3).2,free.visit _ _ _ _ _ hw h2⟩
    · cases ok_inj step; exact ⟨hg,hw⟩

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
theorem turn_plain {M : Type} (inst : core.ops.function.Fn M Std.Usize (Option Rows)) {group walk} (free : Open (σ := σ) M group walk)
    {t : bald_resolve_lazy_table.LazyTable} {c : Chosen (σ := σ)} {members : M} {queue causes} {live : Slice Bool} {definitions} {scan : Scan (σ := σ)}
    {v : Visit} {s : Std.U32} {i : Std.Usize} {b c' queue' scan'} {q : Entry} (at_ : queue.val[i.val]? = some q) (plain : q.upgrade_common = false)
    (hg : group c.group_passes) (hw : walk c.map_walk)
    (run : bald_resolve_extract_drain.has_turn inst t c members (queue,causes,live) definitions scan (v,s,i) = ok (b,c',queue',scan')) :
    queue' = queue ∧ Kept c c' ∧ group c'.group_passes ∧ walk c'.map_walk ∧ ∃ target, q.target = ok target ∧
      ((live.val[target.val]? = some true ∧ b = false ∧ scan.pending.discard_current target = ok scan'.pending ∧ scan'.visited = scan.visited ∧ scan'.defined = scan.defined) ∨
       (live.val[target.val]? = some false ∧ scan'.pending = scan.pending ∧ scan'.visited = v ∧
        (scan.visited = v → scan'.defined = scan.defined) ∧ (scan.visited ≠ v → bald_resolve_lazy_buffers.seen.DefinitionSet.clear scan.defined = ok scan'.defined) ∧
        ∃ key known, q.entry.key = ok key ∧ bald_resolve_lazy_buffers.seen.DefinitionSet.contains scan'.defined key = ok known ∧
          (known = true → b = false) ∧ (known = false → Walked t c q target (!b)))) := by
  unfold bald_resolve_extract_drain.has_turn at run
  simp only [uncurry] at run
  obtain ⟨k,_,run⟩ := bound run
  obtain ⟨⟨c1,passed⟩,h1,run⟩ := bound run
  obtain ⟨w1,g1,rfl,hg1,hw1⟩ := over_exact free hg hw h1
  obtain ⟨⟨growth,w2⟩,h2,run⟩ := bound run
  have hw2 := free.visit _ _ _ _ _ hw1 h2
  obtain ⟨⟨allowed,g2⟩,h3,run⟩ := bound run
  obtain ⟨rfl,hg2⟩ := free.allows _ _ _ _ hg1 h3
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
    exact ⟨rfl,⟨w2,g2,_,rfl⟩,hg2,hw2,target,h5,.inl ⟨flag,rfl,h7,rfl,rfl⟩⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨w3,h7,run⟩ := bound run
    have hw3 := free.advance _ _ _ _ _ _ _ hw2 h7
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨⟨allows_,w4⟩,h8,run⟩ := bound run
    obtain ⟨rfl,hw4⟩ := free.script _ _ _ _ _ _ hw3 h8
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
      exact ⟨rfl,⟨w4,g2,seen,rfl⟩,hg2,hw4,target,h5,.inr ⟨flag,rfl,rfl,names_.1,names_.2,key,known,h12,h13,verdict⟩⟩
    | false =>
      cases ok_inj run
      exact ⟨rfl,⟨w4,g2,_,rfl⟩,hg2,hw4,target,h5,.inr ⟨flag,rfl,rfl,names_.1,names_.2,key,known,h12,h13,verdict⟩⟩

#print axioms turn_plain

end ScanDrop
