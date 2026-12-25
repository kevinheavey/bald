import SettleRun
import ScanKeeps

/-! What every step of the drain keeps: a contested name stays on record, and the names that a group defines later stay the same.
So the end of a drain says that no step contested a name, and its start says that there are no such names. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
namespace DrainKeeps
open PartialLoop SettleRun SegmentClaims
open SeedNeeds (Table Entry)
open ServeStep (Member Takes)
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- `d` comes after `c`. -/
def Kept (c d : Chosen (σ := σ)) : Prop := (c.contested.1 = true → d.contested.1 = true) ∧ d.group_shadows = c.group_shadows

omit [Calls σ] in
theorem Kept.refl (c : Chosen (σ := σ)) : Kept c c := ⟨id,rfl⟩
omit [Calls σ] in
theorem Kept.trans {c d e : Chosen (σ := σ)} (h : Kept c d) (g : Kept d e) : Kept c e := ⟨g.1 ∘ h.1,g.2.trans h.2⟩

private theorem plain_kept {c c' : Chosen (σ := σ)} {t : Table} {q : Entry} {i : Std.Usize} {b} (plain : q.upgrade_common = false)
    (run : Chosen.admits c t q i = ok (b,c')) : Kept c c' := by
  refine ⟨fun x => ?_,(ScanKeeps.admits_keeps plain run).1.2.1⟩
  obtain ⟨multi,_,what⟩ := ClaimStep.admits_exact plain run
  cases multi with
  | false => simp only [Bool.false_eq_true,ite_false] at what; rw [what.2.1]; exact x
  | true =>
    simp only [ite_true] at what
    obtain ⟨_,_,_,_,_,what⟩ := what
    split at what
    · rw [what.2.1]; exact x
    · obtain ⟨_,_,r,_⟩ := what; rw [r,x]; rfl

private theorem redefined_kept {c c' : Chosen (σ := σ)} {order} {i : Std.Usize} (run : Chosen.note_redefined c order i = ok c') : Kept c c' := by
  obtain ⟨_,a,b⟩ := ClaimStep.redefined_same run
  exact ⟨fun x => by rw [a]; exact x,b⟩

theorem admits_kept {c c' : Chosen (σ := σ)} {t : Table} {q : Entry} {i : Std.Usize} {b} (run : Chosen.admits c t q i = ok (b,c')) : Kept c c' := by
  cases up : q.upgrade_common with
  | false => exact plain_kept up run
  | true =>
    obtain ⟨entry,member,fallback,upgrade,later,group,here,early,blocked,expression,late⟩ := q
    cases up
    unfold Chosen.admits at run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨dup,_,run⟩ := bound run
    obtain ⟨fields,first,run⟩ := bound run
    simp only [ite_true] at first run
    cases dup with
    | false =>
      cases ok_inj first
      cases ok_inj run
      exact .refl c
    | true =>
      simp only [ite_true] at first
      obtain ⟨c1,noted,first⟩ := bound first
      cases ok_inj first
      cases ok_inj run
      exact redefined_kept noted

omit [Calls σ] in
theorem noted_kept {c c' : Chosen (σ := σ)} {t q i} (h : c.note_lld_pick t q i = ok c') : Kept c c' := by
  obtain ⟨_,_,_,e⟩ := PickNotes.noted_only h; rw [e]; exact ⟨id,rfl⟩

section
variable {M R : Type} (members : core.ops.function.Fn M Std.Usize (Option Member))
  (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
  (m : M) (rename : R) (why : Bool) (raise : Table → Member → Table → Prop)

theorem claiming_kept {t : Table} {seg : List Entry} {ps taken out} {c c' : Chosen (σ := σ)} (run : Claiming members m t seg ps taken c out c') : Kept c c' := by
  induction run with
  | nil => exact .refl _
  | again _ _ ih => exact ih
  | refuse _ _ ad _ ih => exact (admits_kept ad).trans ih
  | claim _ _ ad _ re note _ done stays _ ih =>
    exact ((((admits_kept ad).trans ⟨fun x => by rw [re.1]; exact x,re.2⟩).trans (noted_kept note)).trans ⟨stays,done.shadows⟩).trans ih

theorem takes_kept {t later : Table} {q : Entry} {i : Std.Usize} {queue : alloc.vec.Vec Entry} {causes : AppendRows.Causes} {position : Std.Usize} {flags flags' : Slice Bool}
    {admitted after : Chosen (σ := σ)} {causes' : AppendRows.Causes} {queue' : alloc.vec.Vec Entry} (takes : Takes members names t later m rename why q i queue causes position flags admitted (.Ok (some i)) after causes' queue' flags') :
    Kept admitted after := by
  have start {marks noted cause before} (note : Chosen.note_lld_pick { admitted with triggers := marks } t q i = ok noted)
      (reason : bald_resolve_extract_chosen.reasons.Chosen.extraction_cause members noted t i m (queue.deref,causes.deref) position = ok (cause,before)) : Kept admitted before := by
    obtain ⟨_,e⟩ := PickNotes.caused_only reason
    have one : Kept admitted noted := .trans (d := { admitted with triggers := marks }) ⟨id,rfl⟩ (noted_kept note)
    exact one.trans (by rw [e]; exact ⟨id,rfl⟩)
  rcases takes.what with ⟨_,_,_,_,_,_,note,reason⟩ | ⟨s,_,marks,noted,cause,before,claimed,raised,note,reason,claim,_,rest⟩
  · exact start note reason
  cases raised with
  | Err _ => obtain ⟨_,h⟩ := rest; cases h
  | Ok _ =>
    obtain ⟨_,_,_,_,e,_⟩ := rest
    subst e
    obtain ⟨_,_,_,_,_,_,done,stays⟩ := ClaimRows.claims_exact claim
    exact (start note reason).trans ⟨stays,done.shadows⟩

/-- **A step takes no contested name off the record**, and it leaves the names that a group defines later alone. -/
theorem step_kept {t t' : Table} {s s' : State (σ := σ)} {new} (step : Step members names m rename why raise t s t' s' new) : Kept s.chosen s'.chosen := by
  cases step with
  | idle => exact .refl _
  | refuse _ _ _ _ ad => exact admits_kept ad
  | load _ _ _ _ ad takes => exact (admits_kept ad).trans (takes_kept members names m rename why takes)
  | batch b =>
    obtain ⟨_,last,_,run,_,report,shadows⟩ := b.claims
    exact (claiming_kept members m run).trans ⟨fun x => by rw [report]; exact x,shadows⟩

theorem steps_kept {t t' : Table} {s s' : State (σ := σ)} (run : Steps members names m rename why raise t s t' s') : Kept s.chosen s'.chosen := by
  induction run with
  | nil => exact .refl _
  | cons one _ ih => exact (step_kept members names m rename why raise one).trans ih
#print axioms step_kept
#print axioms steps_kept
end
end DrainKeeps
