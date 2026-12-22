import LinkReferenceRiscVBound
import LinkReferenceRelaxSearchProofs

/-! The width search can use any encoder which reports the chosen
edits and their mandatory alignment padding on success. -/
namespace LinkReference.RiscV
open Arch RelaxSearch

private theorem feasible {solve : Solve} {choices s} :
    (solve choices).toOption = some s ↔ solve choices = .ok s := by
  cases solve choices <;> simp [Except.toOption]

def Forecasts (solve : Solve) (rs : List Fixup) :=
  ∀ choices s, solve choices = .ok s →
    s.choices = choices ∧ s.edits = forecast (padRows rs) choices

theorem forecast_widths {solve rs} (ok : Forecasts solve rs) (ws : List Window := [])
    (fits : ∀ es s, solve es = .ok s → ws.all (·.fits s.edits) := by intro _ _ _; rfl) :
    (widths solve (padRows rs) ws).Bounded := by
  intro rows acc limit bound result plan out linked
  simp only [widths,decide_eq_true_eq] at bound
  split at bound <;> try contradiction
  rename_i order
  cases bound
  obtain ⟨same,edits⟩ := ok _ _ (feasible.mp linked)
  obtain ⟨net,raw⟩ := forecast_bound order plan
  have legal := fits _ _ (feasible.mp linked)
  rw [edits] at legal
  have cap := Window.limit_bound plan legal net
  have total := forecast_saves (padRows rs) result
  change RelaxSearch.covers _ out.score = true
  simp [RelaxSearch.covers,Solution.score,same,edits]
  omega

def Allowed (available choices : List Edit) := Plan Edit.alternatives (ordered available) [] choices

theorem width_search {solve rs} (ok : Forecasts solve rs) (available) (ws : List Window := [])
    (fits : ∀ es s, solve es = .ok s → ws.all (·.fits s.edits) := by intro _ _ _; rfl) :
    (widths solve (padRows rs) ws).Best
      (fun s => ∃ choices, Allowed available choices ∧ solve choices = .ok s)
      (optimizeFrom solve rs available ws).toOption := by
  have possible : (widths solve (padRows rs) ws).Necessary := by
    rintro rows acc s ⟨es,plan,linked⟩
    have result := feasible.mp (show (solve es).toOption = some s from linked)
    have allowed := fits _ _ result
    rw [(ok _ _ result).2] at allowed
    simp only [widths,decide_eq_true_eq]
    split
    · exact Window.possible_of_fits (by assumption) plan allowed
    rfl
  have spec := Problem.optimal _ (forecast_widths ok ws fits) (ordered available) possible
  have valid (s) :
      (widths solve (padRows rs) ws).Feasible (ordered available) [] s ↔
      ∃ choices, Allowed available choices ∧ solve choices = .ok s := by
    simp only [Problem.Feasible,widths,Allowed,feasible]
  rw [show _ = _ from funext (fun s => propext (valid s))] at spec
  unfold optimizeFrom
  split <;> rename_i h <;> rw [h] at spec <;> exact spec

end LinkReference.RiscV
