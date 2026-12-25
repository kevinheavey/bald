import UndefinedNames

/-! Which states the surroundings of a link go through while Bald binds names: those that their own functions lead to. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_bind_undefined
universe u v w
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ] {S : Type u} {inst : bind.Surroundings (σ := σ) S} {rules : bind.Rules}

/-- Two steps with a result. -/
theorem passed {α : Type v} {β : Type w} {m : Result α} {f : α → Result β} {out : β} (h : Std.bind m f = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

theorem equal {α : Type v} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-- No question to the surroundings ends `P`. -/
structure Keeps (inst : bind.Surroundings (σ := σ) S) (P : S → Prop) : Prop where
  has_section : ∀ {s n b t}, inst.has_section s n = ok (b,t) → P s → P t
  has_input_section : ∀ {s n b t}, inst.has_input_section s n = ok (b,t) → P s → P t
  has_output_section : ∀ {s n b t}, inst.has_output_section s n = ok (b,t) → P s → P t
  renamed : ∀ {s n b t}, inst.renamed s n = ok (b,t) → P s → P t
  spelled : ∀ {s n b t}, inst.spelled s n = ok (b,t) → P s → P t
  assigned : ∀ {s n b t}, inst.assigned s n = ok (b,t) → P s → P t
  library_needs : ∀ {s n b t}, inst.library_needs s n = ok (b,t) → P s → P t
  provided : ∀ {s i g b t}, inst.provided s i g = ok (b,t) → P s → P t

/-- Questions to the surroundings lead from `s` to `t`. -/
def Reached (inst : bind.Surroundings (σ := σ) S) (s t : S) : Prop := ∀ P : S → Prop, Keeps inst P → P s → P t

theorem Reached.refl {s : S} : Reached inst s s := fun _ _ h => h
theorem Reached.trans {s t u : S} (a : Reached inst s t) (b : Reached inst t u) : Reached inst s u := fun P k h => b P k (a P k h)

/-- Each result of `m` has a state with `P`. -/
private def Ends {α : Type v} (P : S → Prop) (last : α → S) (m : Result α) : Prop := ∀ x, m = ok x → P (last x)

private theorem Ends.done {α : Type v} {P : S → Prop} {last : α → S} {x : α} (h : P (last x)) : Ends P last (ok x) := by
  intro y e
  rwa [← show x = y by simpa using e]
/-- A step that has nothing to do with the state. -/
private theorem Ends.skip {α : Type v} {β : Type w} {P : S → Prop} {last : β → S} {m : Result α} {f : α → Result β} (h : ∀ x, Ends P last (f x)) :
    Ends P last (Std.bind m f) := by
  intro y e
  obtain ⟨x,_,e⟩ := passed e
  exact h x y e
private theorem Ends.step {α : Type v} {β : Type w} {P : S → Prop} {first : α → S} {last : β → S} {m : Result α} {f : α → Result β} (a : Ends P first m)
    (h : ∀ x, P (first x) → Ends P last (f x)) : Ends P last (Std.bind m f) := by
  intro y e
  obtain ⟨x,is,e⟩ := passed e
  exact h x (a x is) y e
/-- A step that returns the state in front. -/
private theorem Ends.carry {β : Type w} {γ : Type v} {P : S → Prop} {last : β → S} {m : Result (S × γ)} {f : S × γ → Result β} (a : Ends P (·.1) m)
    (h : ∀ x, P x.1 → Ends P last (f x)) : Ends P last (Std.bind m f) := a.step h
private theorem Ends.ite {α : Type v} {P : S → Prop} {last : α → S} {c : Prop} [Decidable c] {m n : Result α} (yes : Ends P last m) (no : Ends P last n) :
    Ends P last (if c then m else n) := by
  split <;> assumption

/-- Go through the code. `calls` has one rule for each call that takes a state. -/
local macro "follow" "[" calls:term,* "]" : tactic => `(tactic|
  repeat' first
    | (refine Ends.done ?_; assumption)
    | refine Ends.ite ?_ ?_
    | (first $[| (refine $calls ?_; assumption)]*)
    | (first $[| (refine Ends.step ($calls ?_) ?_; assumption; intro ⟨_,_⟩ _; try simp only [uncurry])]*)
    | (refine Ends.carry ?_ ?_; rotate_left; intro ⟨_,_⟩ _; try simp only [uncurry])
    | (refine Ends.skip ?_; intro x; try obtain ⟨_,_⟩ : _ × _ := x; try simp only [uncurry])
    | split
    | dsimp only)

private theorem asked {α β : Type} {P : S → Prop} {call : S → α → Result (β × S)} (k : ∀ {s n b t}, call s n = ok (b,t) → P s → P t) {s : S} {n : α}
    (h : P s) : Ends P (·.2) (call s n) := fun ⟨_,_⟩ e => k e h
private theorem offered {P : S → Prop} (k : Keeps inst P) {s : S} {i : Std.Usize} {g : bald_resolve_types.Global (σ := σ)} (h : P s) :
    Ends P (·.2) (inst.provided s i g) := fun ⟨_,_⟩ e => k.provided e h
private theorem renamed_ends {P : S → Prop} (k : Keeps inst P) {s : S} {n} (h : P s) : Ends P (·.2) (bind.bounds_renamed inst s n) := by
  unfold bind.bounds_renamed
  follow [asked k.has_section, asked k.has_input_section, asked k.has_output_section, asked k.renamed, asked k.spelled, asked k.assigned, asked k.library_needs]
private theorem loader_ends {P : S → Prop} (k : Keeps inst P) {s : S} {g : bald_resolve_types.Global (σ := σ)} {w} (h : P s) : Ends P (·.2) (bind.left_to_loader inst rules s g w) := by
  unfold bind.left_to_loader
  follow [renamed_ends k]
private theorem measures_ends {P : S → Prop} (k : Keeps inst P) {s : S} {n} (h : P s) : Ends P (·.2) (bind.measures_section inst rules s n) := by
  unfold bind.measures_section
  follow [asked k.has_section, asked k.has_input_section, asked k.has_output_section, asked k.renamed, asked k.spelled, asked k.assigned, asked k.library_needs]
private theorem load_ends {P : S → Prop} (k : Keeps inst P) {s : S} {n} (h : P s) : Ends P (·.2) (bind.bounds_load_image inst rules s n) := by
  unfold bind.bounds_load_image
  follow [asked k.has_section, asked k.has_input_section, asked k.has_output_section, asked k.renamed, asked k.spelled, asked k.assigned, asked k.library_needs]
private theorem spelled_ends {P : S → Prop} (k : Keeps inst P) {s : S} {n} (h : P s) : Ends P (·.2) (bind.bounds_spelled inst rules s n) := by
  unfold bind.bounds_spelled
  follow [asked k.has_section, asked k.has_input_section, asked k.has_output_section, asked k.renamed, asked k.spelled, asked k.assigned, asked k.library_needs]
private theorem section_ends {P : S → Prop} (k : Keeps inst P) {s : S} {g : bald_resolve_types.Global (σ := σ)} (h : P s) : Ends P (·.2.2) (bind.bounds_section inst rules s g) := by
  unfold bind.bounds_section
  follow [asked k.has_section, asked k.has_input_section, asked k.has_output_section, asked k.renamed, asked k.spelled, asked k.assigned, asked k.library_needs]
private theorem image_ends {P : S → Prop} (k : Keeps inst P) {s : S} {n} (h : P s) : Ends P (·.2) (bind.is_image_symbol inst rules s n) := by
  unfold bind.is_image_symbol
  follow [asked k.has_section, asked k.has_input_section, asked k.has_output_section, asked k.renamed, asked k.spelled, asked k.assigned, asked k.library_needs]
private theorem import_ends {P : S → Prop} (k : Keeps inst P) {s : S} {at_ i} {g : bald_resolve_types.Global (σ := σ)} {out} (h : P s) : Ends P (·.2.2) (bind.import inst rules s at_ i g out) := by
  unfold bind.import
  follow [loader_ends k, offered k]
private theorem bind_ends {P : S → Prop} (k : Keeps inst P) {s : S} {at_ i} {g : bald_resolve_types.Global (σ := σ)} {out} (h : P s) : Ends P (·.2.2) (bind.bind inst rules s at_ i g out) := by
  unfold bind.bind
  follow [image_ends k, section_ends k, spelled_ends k, load_ends k, measures_ends k, import_ends k]

/-- Binding one name asks the surroundings and nothing else. -/
theorem bind_reached {s t : S} {at_ i} {g g' : bald_resolve_types.Global (σ := σ)} {out out'}
    (ran : bind.bind inst rules s at_ i g out = ok (g',out',t)) : Reached inst s t := fun _ k h => bind_ends k h _ ran
theorem image_reached {s t : S} {n b} (ran : bind.is_image_symbol inst rules s n = ok (b,t)) : Reached inst s t := fun _ k h => image_ends k h _ ran
theorem section_reached {s t : S} {g g' : bald_resolve_types.Global (σ := σ)} {b} (ran : bind.bounds_section inst rules s g = ok (b,g',t)) :
    Reached inst s t := fun _ k h => section_ends k h _ ran
theorem spelled_reached {s t : S} {n o} (ran : bind.bounds_spelled inst rules s n = ok (o,t)) : Reached inst s t := fun _ k h => spelled_ends k h _ ran
theorem load_reached {s t : S} {n b} (ran : bind.bounds_load_image inst rules s n = ok (b,t)) : Reached inst s t := fun _ k h => load_ends k h _ ran
theorem measures_reached {s t : S} {n b} (ran : bind.measures_section inst rules s n = ok (b,t)) : Reached inst s t :=
  fun _ k h => measures_ends k h _ ran

#print axioms bind_reached
end bald_resolve_bind_undefined
