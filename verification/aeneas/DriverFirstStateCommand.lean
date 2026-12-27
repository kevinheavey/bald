import DriverFirstState
import DriverProductionCommand

/-! Supply the initial state to the existing GNU command proof. -/
namespace LinkReference.Equivalence.DriverFirstState
open Aeneas Aeneas.Std Result bald_args BaldStageCommand
open CommandOptions CommandWords DriverGnuDomain DriverStripParity DriverProductionCommand
open CoreLink (Files)

variable {σ : Type} [Foreign σ] {v : Leaves σ}
  {w : bald_args_plain.words.Before (σ := σ)}
  {disk : Files} {strip : Bool} {paths : List String}

/-- The slice and Before come from the caller. The state is obtained here.
The same state and the same Before reach words::start. -/
theorem consume (calls : Returns v) (quiet : Quiet w)
    (h : Domain disk (argv strip paths)) {line : Slice Str}
    (texts : List.Forall₂ Text line.val (argv strip paths)) :
    ∃ s b, First s w ∧ leaves s = v ∧ ReadAll line s w b ∧
      Carries (scanned strip paths) b ∧
      settings b (argv strip paths) = projected strip paths := by
  obtain ⟨s,start,e⟩ := first calls quiet
  obtain ⟨b,run,c⟩ := DriverProductionCommand.consume h texts start
  exact ⟨s,b,start,e,run,c,projection c⟩

#print axioms consume
end LinkReference.Equivalence.DriverFirstState
