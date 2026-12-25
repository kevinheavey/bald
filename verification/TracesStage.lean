import ClaimStages

/-! What the stage for stack traces owes to the claim about whole links: the condition `stack traces` of `Case.conditions`, which says that the table
`.sframe` tells for each function what the inputs say about it. Stream 129 proves it. -/
namespace SystemLink.Meaning.Case
open Std
open LinkReference.Equivalence (Stage Delivers)

/-- The stage has only one condition. -/
theorem delivers_traces {c : Case} (right : c.traceable = true) : Delivers Stage.traces c := by
  intro x mem own
  simp only [conditions,List.mem_cons,List.not_mem_nil,or_false] at mem
  repeat' rcases mem with rfl | mem
  all_goals first
    | exact right
    | (exfalso; dsimp only at own; revert own; decide)
    | (subst mem; exfalso; dsimp only at own; revert own; decide)

/-- No object has a table that takes part. -/
def Untraced (c : Case) : Prop := ∀ s ∈ Live.places c.link.source,
  Traces.named c.link.source.files[s.1]!.sections[s.2]! = true → c.link.source.dropped[s.1]!.contains s.2 = true

/-- A loop that passes over each element changes nothing. -/
private theorem passed {σ : Type} (f : α → σ → Option (ForInStep σ)) (init : σ) : ∀ (l : List α), (∀ a ∈ l, f a init = some (.yield init)) →
    forIn l init f = some init
  | [], _ => rfl
  | a::l, all => by
    rw [List.forIn_cons,all a (by simp)]
    exact passed f init l fun b mem => all b (by simp [mem])

theorem traced_of_untraced {c : Case} (none_ : c.Untraced) : c.traced = some ([],[]) := by
  unfold traced
  dsimp only
  rw [passed _ _ _ fun s mem => ?_]
  · rfl
  · dsimp only
    rw [ite_eq_left]
    · rfl
    · cases named : Traces.named c.link.source.files[s.1]!.sections[s.2]!
      · rfl
      · simpa using none_ s mem named

/-- A link without such tables owes nothing, if the file has no header for one. -/
theorem traceable_of_untraced {c : Case} (none_ : c.Untraced) (bare : c.traces = none) : c.traceable = true := by
  unfold traceable
  rw [traced_of_untraced none_]
  simp [bare]

end SystemLink.Meaning.Case
