import Control_bald_resolve_run

/-! Callback effects in the ULLBC of bald-resolve-run/src/steps.rs.
Keep only normal flow, taking GNU mode in before_numbers and no version
folding in bind. All other switches, including the loops in after_forced,
are unrestricted. Operand certificates below fix the meanings of the sites. -/
namespace LinkReference.Equivalence.DriverSavedCursor
open Aeneas.Control Control_bald_resolve_run
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

inductive Step where
  | reset | extend | pendingDefault | classify
  deriving DecidableEq

def steps (p : Program) (v : View Step) := traces p v 256

def frameView : View Step := {}

def resetView : View Step where
  emit pc _ := if pc == 2 then [.reset] else []
  onEdge pc c := if pc == 0 && c != .arm "false" then none else some []

def bindView : View Step where
  emit pc _ := match pc with
    | 2 => [.extend]
    | 12 => [.pendingDefault]
    | 35 => [.classify]
    | _ => []
  onEdge pc c := if pc == 3 && c != .arm "false" then none else some []

theorem resetSteps : steps fn_reset resetView = some [[.reset]] := by rfl
theorem bindSteps : steps fn_bind bindView = some [[.extend,.pendingDefault,.classify]] := by rfl
theorem targetSteps : steps fn_target frameView = some [[]] := by rfl
theorem beforeSteps : steps fn_before frameView = some [[]] := by rfl
theorem afterSteps : steps fn_after frameView = some [[]] := by rfl
theorem aliasesSteps : steps fn_aliases frameView = some [[]] := by rfl

#print axioms resetSteps
#print axioms bindSteps
#print axioms targetSteps
#print axioms beforeSteps
#print axioms afterSteps
#print axioms aliasesSteps

end LinkReference.Equivalence.DriverSavedCursor
