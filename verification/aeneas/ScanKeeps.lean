import ScanListed
import PickNotes

/-! What the scan keeps while `admits` decides and a member writes down its definitions: the walk over the
archive maps, the names that a group defines later, and for `admits` also the names that each archive has defined. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
open PartialLoop
open ScanRecord (Names Name Kind Record Wrotes)
namespace ScanKeeps
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- The walk, the names that a group defines later, the notes about its passes, the visit and the way to go through the queue are the same. -/
def Same (c d : Chosen (σ := σ)) : Prop := d.map_walk = c.map_walk ∧ d.group_shadows = c.group_shadows ∧ d.group_passes = c.group_passes ∧ d.visit = c.visit ∧ d.order = c.order

omit [Calls σ] in
theorem Same.trans {c d e : Chosen (σ := σ)} (h : Same c d) (g : Same d e) : Same c e := ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,g.2.2.2.1.trans h.2.2.2.1,g.2.2.2.2.trans h.2.2.2.2⟩

omit [Calls σ] in
theorem noted {c c' : Chosen (σ := σ)} {t q i} (h : c.note_lld_pick t q i = ok c') : Same c c' := by
  obtain ⟨_,_,_,e⟩ := PickNotes.noted_only h; rw [e]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem caused {M : Type} {members : core.ops.function.Fn M Std.Usize _} {c c' : Chosen (σ := σ)} {t i} {m : M} {p at_ x}
    (h : bald_resolve_extract_chosen.reasons.Chosen.extraction_cause members c t i m p at_ = ok (x,c')) : Same c c' := by
  obtain ⟨_,e⟩ := PickNotes.caused_only h; rw [e]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem redefined_keeps {c c' : Chosen (σ := σ)} {order m} (run : Chosen.note_redefined c order m = ok c') : Same c c' ∧ c'.walked = c.walked := by
  unfold Chosen.note_redefined at run
  obtain ⟨b,_,run⟩ := bound run
  cases b with
  | true =>
    simp only [ite_true] at run
    obtain ⟨_,_,run⟩ := bound run
    cases ok_inj run; exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨b,_,run⟩ := bound run
    cases b with
    | true => cases ok_inj run; exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run
      obtain ⟨_,_,run⟩ := bound run
      cases ok_inj run; exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem admits_keeps {c c' : Chosen (σ := σ)} {t : bald_resolve_lazy_table.LazyTable} {q : bald_resolve_extract_queue.QueueEntry} {i : Std.Usize} {b : Bool}
    (plain : q.upgrade_common = false) (run : Chosen.admits c t q i = ok (b,c')) : Same c c' ∧ c'.walked = c.walked := by
  obtain ⟨entry,member,fallback,upgrade,later,group,here,early,blocked,expression,late⟩ := q
  cases plain
  unfold Chosen.admits at run
  replace run := bound run
  obtain ⟨_,_,run⟩ := run
  replace run := bound run
  obtain ⟨dup,_,run⟩ := run
  replace run := bound run
  obtain ⟨fields,first,run⟩ := run
  have start : ∃ x : Chosen (σ := σ), fields = (x.shared_commons,x.reasons,x.causal_only,x.triggers,x.read_at,x.library_passes,x.drawing,x.followed,x.released_late,x.missed_late,x.released_needed,x.load_at,x.restart_on_conflict,x.map_walk,x.group_passes,x.weak_definers,x.weak_pairs,x.weak_order,x.providers,x.contested,x.order,x.lld_frontiers,x.lld_omit_member_causes,x.lld_picks,x.lld_conflict,x.last_lld_load,x.lld_shadowed,x.walked,x.drains,x.seeds,x.redefined,x.unproved,x.sweeps,x.group_shadows,x.visit,x.strong_definers) ∧
      Same c x ∧ x.walked = c.walked := by
    clear run
    cases dup with
    | false => exact ⟨c,(ok_inj first).symm,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    | true =>
      simp only [ite_true,Bool.false_eq_true,ite_false] at first
      replace first := bound first
      obtain ⟨_,_,first⟩ := first
      replace first := bound first
      obtain ⟨b7,_,first⟩ := first
      cases b7 with
      | false => exact ⟨c,(ok_inj first).symm,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
      | true =>
        simp only [ite_true] at first
        replace first := bound first
        obtain ⟨c1,noted,first⟩ := first
        exact ⟨c1,(ok_inj first).symm,redefined_keeps noted⟩
  clear first
  obtain ⟨x,rfl,same⟩ := start
  dsimp only at run
  simp only [Bool.false_eq_true,ite_false] at run
  replace run := bound run
  obtain ⟨multi,_,run⟩ := run
  cases multi with
  | false => cases ok_inj run; exact same
  | true =>
    simp only [ite_true] at run
    replace run := bound run
    obtain ⟨_,_,run⟩ := run
    replace run := bound run
    obtain ⟨⟨_,_⟩,_,run⟩ := run
    replace run := bound run
    obtain ⟨⟨⟨_,_⟩,_⟩,_,run⟩ := run
    simp only [uncurry] at run
    split at run
    · cases ok_inj run; exact same
    · replace run := bound run
      obtain ⟨_,_,run⟩ := run
      replace run := bound run
      obtain ⟨both,_,run⟩ := run
      replace run := bound run
      obtain ⟨_,_,run⟩ := run
      replace run := bound run
      obtain ⟨⟨_,_⟩,_,run⟩ := run
      cases both <;> cases ok_inj run <;> exact same

omit [Calls σ] in
private theorem claim_keeps {c c' : Chosen (σ := σ)} {order} {i k : Std.Usize} {claim} (run : Chosen.claim_name c order i claim k = ok c') : Same c c' := by
  unfold Chosen.claim_name at run
  obtain ⟨⟨e,back⟩,_,run⟩ := bound run
  obtain ⟨⟨⟨j,cl⟩,put⟩,_,run⟩ := bound run
  obtain ⟨b,_,run⟩ := bound run
  cases b with
  | false => cases ok_inj run; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | true =>
    simp only [ite_true] at run
    split at run
    · obtain ⟨b1,_,run⟩ := bound run
      cases b1 with
      | true => cases ok_inj run; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
      | false =>
        obtain ⟨⟨_,set⟩,_,run⟩ := bound run
        cases ok_inj run; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    · cases ok_inj run; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

omit [Calls σ] in
private theorem record_keeps {r : Record} {c c' : Chosen (σ := σ)} {d d' : Names} {e : Name} {k : Kind}
    (run : bald_resolve_extract_drain.OrderedRecord.Insts.Bald_resolve_extract_symbolsRecord0ChosenDefinitionSet.record r c d e k = ok (c',d')) : Same c c' := by
  unfold bald_resolve_extract_drain.OrderedRecord.Insts.Bald_resolve_extract_symbolsRecord0ChosenDefinitionSet.record at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨twice,_,run⟩ := bound run
  obtain ⟨several,_,run⟩ := bound run
  obtain ⟨fields,h4,run⟩ := bound run
  have claims : ∃ x : Chosen (σ := σ), fields = (x.shared_commons,x.reasons,x.causal_only,x.triggers,x.read_at,x.library_passes,x.drawing,x.followed,x.released_late,x.missed_late,x.released_needed,x.load_at,x.restart_on_conflict,x.map_walk,x.group_passes,x.weak_definers,x.weak_pairs,x.weak_order,x.providers,x.contested,x.order,x.lld_frontiers,x.lld_omit_member_causes,x.lld_picks,x.lld_conflict,x.last_lld_load,x.lld_shadowed,x.walked,x.drains,x.seeds,x.redefined,x.unproved,x.sweeps,x.group_shadows,x.visit,x.strong_definers) ∧ Same c x := by
    cases several with
    | true =>
      obtain ⟨x,h,fin⟩ := bound h4
      exact ⟨x,(ok_inj fin).symm,claim_keeps h⟩
    | false =>
      cases twice with
      | false => exact ⟨c,(ok_inj h4).symm,rfl,rfl,rfl,rfl,rfl⟩
      | true =>
        obtain ⟨w,_,fin⟩ := bound h4
        cases w with
        | true =>
          obtain ⟨x,h',fin⟩ := bound fin
          exact ⟨x,(ok_inj fin).symm,claim_keeps h'⟩
        | false => exact ⟨c,(ok_inj fin).symm,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨x,rfl,same⟩ := claims
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  cases twice with
  | false => cases ok_inj run; exact same
  | true =>
    obtain ⟨⟨_,_⟩,_,run⟩ := bound run
    cases ok_inj run; exact same

omit [Calls σ] in
/-- All definitions of a member. -/
theorem writes_keep {r : Record} {c c' : Chosen (σ := σ)} {d d' : Names} {es : List (Name × Kind)}
    (all : Wrotes bald_resolve_extract_drain.OrderedRecord.Insts.Bald_resolve_extract_symbolsRecord0ChosenDefinitionSet r c d es c' d') : Same c c' := by
  induction all with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | snoc _ step ih => exact ih.trans (record_keeps step)

omit [Calls σ] in
/-- Whether an archive has defined a name. -/
theorem walked_exact {c : Chosen (σ := σ)} {x : Std.Usize × Std.Usize} {b : Bool}
    (run : std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket (Std.Usize × Std.Usize))
      (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize) c.walked x = ok b) : b = true ↔ x ∈ c.walked.keys := by
  have same : ∀ y, (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize).partialEqInst.eq y x = ok (decide (y = x)) := by
    intro y
    obtain ⟨a,b⟩ := x
    obtain ⟨c,d⟩ := y
    change core.tuple.PartialEqPair.eq _ _ _ _ = _
    have e (u v : Std.Usize) : core.cmp.EqUsize.partialEqInst.eq u v = ok (decide (u = v)) := rfl
    unfold core.tuple.PartialEqPair.eq
    rw [e]
    by_cases h : c = a <;> simp [h]
  rw [std.collections.hash.set.HashSet.contains.spec _ _ _ x id (fun _ _ => rfl) same] at run
  rw [← ok_inj run]
  simp

#print axioms admits_keeps
#print axioms writes_keep
#print axioms walked_exact
end ScanKeeps
