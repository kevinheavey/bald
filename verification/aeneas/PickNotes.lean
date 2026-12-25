import ServeStep

/-! What the drain notes beside its choice: LLD's picks, the cause of a loaded member and the visit in which a member
was loaded. None of them changes a provider or the state of the speculation, and none touches the script walk or the
passes over groups. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen)
namespace PickNotes
open AppendRows
open SeedNeeds (Table Entry)
open ServeStep (Member)
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Calls σ] in
/-- `note_lld_pick` writes only what decides whether LLD's order is another one. -/
theorem noted_only {c c' : Chosen (σ := σ)} {t : Table} {q : Entry} {i : Std.Usize} (run : c.note_lld_pick t q i = ok c') :
    ∃ picks conflict last, c' = { c with lld_picks := picks, lld_conflict := conflict, last_lld_load := last } := by
  unfold Chosen.note_lld_pick at run
  dsimp only at run
  obtain ⟨b,_,run⟩ := bound run
  cases b with
  | false => cases ok_inj run; exact ⟨_,_,_,rfl⟩
  | true =>
    simp only [ite_true] at run
    repeat' first
      | (cases ok_inj run; exact ⟨_,_,_,rfl⟩)
      | (obtain ⟨_,_,run⟩ := bound run)
      | (simp only [uncurry] at run)
      | split at run

/-- `extraction_cause` writes only the index of the reasons. -/
theorem caused_only {M : Type} {members : core.ops.function.Fn M Std.Usize (Option Member)} {c c' : Chosen (σ := σ)} {t : Table} {i : Std.Usize} {m : M} {p} {place : Std.Usize} {x}
    (run : bald_resolve_extract_chosen.reasons.Chosen.extraction_cause members c t i m p place = ok (x,c')) :
    ∃ r, c' = { c with reasons := r } := by
  unfold bald_resolve_extract_chosen.reasons.Chosen.extraction_cause at run
  obtain ⟨queue,causes⟩ := p
  dsimp only at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  split at run
  · cases ok_inj run; exact ⟨_,rfl⟩
  split at run
  · cases ok_inj run; exact ⟨_,rfl⟩
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  cases ok_inj run; exact ⟨_,rfl⟩

omit [Calls σ] in
/-- `visits_mut` gives access to the visits alone. -/
theorem visits_only {c : Chosen (σ := σ)} {o back} (run : c.visits_mut = ok (o,back)) (x) : ∃ order, back x = { c with order := order } := by
  unfold Chosen.visits_mut at run
  split at run
  · cases ok_inj run; exact ⟨_,rfl⟩
  · simp only [lift,bind_ok] at run
    cases ok_inj run; exact ⟨_,rfl⟩
  · cases ok_inj run; exact ⟨_,rfl⟩
  · cases ok_inj run; exact ⟨_,rfl⟩

/-- No name is defined later in a group, if the map of such names is empty. -/
theorem unshadowed {c : Chosen (σ := σ)} (none_ : c.group_shadows.entries = []) {order} {F : Type} {inst : core.ops.function.FnOnce F Unit Bool} {e i} {h : F} :
    Chosen.group_shadow inst c order e i h ≠ ok true := by
  unfold Chosen.group_shadow std.collections.hash.map.HashMap.is_empty
  rw [none_]
  simp

#print axioms unshadowed
#print axioms noted_only
#print axioms caused_only
#print axioms visits_only
end PickNotes
