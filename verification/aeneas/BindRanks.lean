import UndefinedNames

/-! The step for undefined names gives a name a definition without a rank, whatever the output is. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_bind_undefined
universe v w
open bald_resolve_types (Global)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {σ : Type} [Foreign σ] [Calls σ] {S : Type} {inst : bind.Surroundings (σ := σ) S} {rules : bind.Rules}

private theorem halves {α : Type v} {β : Type w} {m : Result α} {f : α → Result β} {out : β} (h : Std.bind m f = ok out) : ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all
private theorem same_ {α : Type v} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-- Follow each branch of a run. -/
local macro "follow" ran:ident : tactic => `(tactic|
  repeat' first
    | (split at $ran:ident)
    | (with_reducible have more := halves $ran:ident
       clear $ran:ident
       obtain ⟨x,step,$ran:ident⟩ := more
       try obtain ⟨_,_⟩ : _ × _ := x
       try simp only [uncurry] at $ran:ident))

private theorem image_rank {g g' : Global (σ := σ)} (ran : bind.define_image_symbol rules g = ok g') : g'.rank = g.rank := by
  unfold bind.define_image_symbol at ran
  follow ran
  all_goals cases same_ ran; rfl

omit [Calls σ] in
private theorem bound_rank {g g' : Global (σ := σ)} (ran : bind.define_bound rules g = ok g') : g'.rank = g.rank := by
  unfold bind.define_bound at ran
  follow ran
  all_goals cases same_ ran; rfl

private theorem section_rank {s s' : S} {g g' : Global (σ := σ)} {b : Bool} (ran : bind.bounds_section inst rules s g = ok (b,g',s')) : g'.rank = g.rank := by
  unfold bind.bounds_section at ran
  follow ran
  all_goals cases same_ ran; rfl

omit [Calls σ] in
private theorem cleared_rank {g h : Global (σ := σ)} {o} (ran : bald_resolve_types.Global.set_strong_ref g o = ok h) : h.rank = g.rank := by
  unfold bald_resolve_types.Global.set_strong_ref at ran
  follow ran
  all_goals cases same_ ran; rfl

private theorem import_rank (final : rules.relocatable = false) {s s' : S} {at_ : Std.Usize} {index} {g g' : Global (σ := σ)} {out out'}
    (ran : bind.import inst rules s at_ index g out = ok (g',out',s')) : g'.rank = g.rank := by
  obtain ⟨o,_,ran⟩ := halves ran
  simp only [final,Bool.false_eq_true,ite_false] at ran
  by_cases visible : g.visibility = 0#u8
  · simp only [visible,ite_true] at ran
    obtain ⟨⟨o,t⟩,_,ran⟩ := halves ran
    simp only [uncurry] at ran
    cases o <;> dsimp only at ran
    all_goals follow ran
    all_goals first
      | (cases same_ ran; rfl)
      | (cases same_ ran; have kept := cleared_rank ‹bald_resolve_types.Global.set_strong_ref _ none = ok _›; exact kept)
  · simp only [visible,ite_false] at ran
    follow ran
    all_goals first
      | (cases same_ ran; rfl)
      | (cases same_ ran; have kept := cleared_rank ‹bald_resolve_types.Global.set_strong_ref _ none = ok _›; exact kept)

theorem bind_rank (final : rules.relocatable = false) {s s' : S} {at_ : Std.Usize} {index} {g g' : Global (σ := σ)} {out out'}
    (ran : bind.bind inst rules s at_ index g out = ok (g',out',s')) : g'.rank = g.rank := by
  obtain ⟨t,start_,ran⟩ := halves ran
  obtain ⟨h,rank,rfl⟩ : ∃ h : Global (σ := σ), h.rank = g.rank ∧
      t = (h.name,h.strong,h.def,h.rank,h.undef_type,h.visibility,h.tls,h.lost_copy,h.version_alias,h.variant_cc,h.unique) := by
    follow start_
    all_goals first
      | exact ⟨g,rfl,(same_ start_).symm⟩
      | exact ⟨{g with strong := 0#u32},rfl,by rename_i cleared; cases same_ cleared; exact (same_ start_).symm⟩
  rw [← rank]
  clear start_ rank
  simp only [uncurry] at ran
  change (bald_resolve_types.Global.impl.name h >>= _) = _ at ran
  obtain ⟨_,_,ran⟩ := halves ran
  obtain ⟨⟨b,s1⟩,_,ran⟩ := halves ran
  simp only [uncurry] at ran
  cases b with
  | true =>
    obtain ⟨_,step,ran⟩ := halves ran
    cases same_ ran
    exact image_rank step
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ran
    obtain ⟨⟨b,g1,s2⟩,second,ran⟩ := halves ran
    simp only [uncurry] at ran
    rw [← section_rank second]
    cases b with
    | true =>
      obtain ⟨_,step,ran⟩ := halves ran
      obtain ⟨_,_,ran⟩ := halves ran
      cases same_ ran
      exact bound_rank step
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ran
      obtain ⟨_,_,ran⟩ := halves ran
      obtain ⟨⟨o,s3⟩,_,ran⟩ := halves ran
      simp only [uncurry] at ran
      cases o with
      | some r =>
        obtain ⟨_,step,ran⟩ := halves ran
        rw [← bound_rank step]
        follow ran
        all_goals cases same_ ran; rfl
      | none =>
        obtain ⟨⟨b,s4⟩,_,ran⟩ := halves ran
        simp only [uncurry] at ran
        cases b with
        | true =>
          simp only [ite_true] at ran
          follow ran
          all_goals cases same_ ran; rfl
        | false =>
          simp only [Bool.false_eq_true,ite_false] at ran
          obtain ⟨⟨b,s5⟩,_,ran⟩ := halves ran
          simp only [uncurry] at ran
          cases b with
          | true =>
            simp only [ite_true] at ran
            follow ran
            all_goals cases same_ ran; rfl
          | false =>
            simp only [Bool.false_eq_true,ite_false] at ran
            exact import_rank final ran

#print axioms bind_rank
end bald_resolve_bind_undefined
