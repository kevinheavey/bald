import DriverFirstStateCommand
import CommandDriver

/-! Reuse only the existing witness interpretation and quiet Before for
nonvacuity. The production theorems do not require a driver. -/
namespace LinkReference.Equivalence.DriverFirstState
open Aeneas Aeneas.Std Result bald_args BaldStageCommand

section
variable {σ : Type} [Foreign σ]

/-- Enabling strip prematurely would leave all four foreign payloads unchanged. -/
def premature (s : bald_args_state.ParseState (σ := σ)) : bald_args_state.ParseState :=
  {s with common := {s.common with args := {s.common.args with strip_all := true}}}

theorem reject {s : bald_args_state.ParseState (σ := σ)} {w} (start : First s w) :
    s.common.args.strip_all = false ∧ leaves (premature s) = leaves s ∧ ¬ First (premature s) w := by
  obtain ⟨_,init,_,_,_,clear,_⟩ := CommandStart.common
  have eq := init.symm.trans start.parts.common
  simp only [ok.injEq] at eq
  rw [eq] at clear
  refine ⟨clear,rfl,fun changed => ?_⟩
  have same := start.fresh.symm.trans changed.fresh
  simp only [ok.injEq] at same
  rw [same] at clear
  exact Bool.noConfusion (show true = false from clear)

end

/-- The four contracts admit a simultaneous witness. Use the generic
constructor even here, without borrowing the witness driver's state. -/
theorem possible :
    ∃ (v : Leaves Unit) (w : bald_args_plain.words.Before (σ := Unit)) (s : bald_args_state.ParseState (σ := Unit)),
      Returns v ∧ First s w ∧ leaves s = v ∧ ¬ First (premature s) w := by
  obtain ⟨d⟩ := CommandDriver.driver_possible
  let v : Leaves Unit := ⟨(),(),(),()⟩
  have calls : Returns v := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨s,h,e⟩ := first calls d.start.quiet
  exact ⟨v,d.before,s,calls,h,e,(reject h).2.2⟩

#print axioms reject
#print axioms possible
end LinkReference.Equivalence.DriverFirstState
