import DriverProductionOutcomeControl
import ArgsDiagnostics

/-! Discharge the reports and warning decisions inside complete_link.
ArgsDiagnostics is the functional extraction rooted at
bald_args_diagnostics::warnings_block_output. -/
namespace DriverProductionOutcome
open Control_bald_driver_reports
open Aeneas.Std

/-- With time_trace and reproduce absent only the two Option tests,
their joins and the Ok assignment remain. No report I/O oracle. -/
def sideReports : Option Bool := do
  let pcs ← walk fn_reports (fun _ => .other) 6 0
  let writes := pcs.flatMap (ops fn_reports)
  match writes with
  | [.assign "_9" "&(*_4).common.time_trace", .assign "_23" "&(*_4).common.reproduce",
      .assign "_40" "()", .assign "_0" "core::result::Result::Ok { _0: move _40 }"] => some true
  | _ => none

theorem sideReports_ok : sideReports = some true := by
  unfold sideReports
  rw [reports.1]
  rfl

/-- The GNU force exception is false on this route (no --noinhibit-exec).
The count is the diagnostic counter *after* report processing. -/
def veto (fatal : Bool) (count : U64) : Option Bool :=
  match (bald_args_diagnostics.warnings_block_output fatal count false).match with
  | .ok b => some b
  | _ => none

theorem veto_eq (fatal : Bool) (count : U64) :
    veto fatal count = some (fatal && count != 0#u64) := by
  cases fatal
  · rfl
  unfold veto bald_args_diagnostics.warnings_block_output
  simp only [ite_true, Bool.true_and]
  cases count != 0#u64 <;> rfl

/-- No file is published by a veto. A valid recording and successful
transaction suffice even if diagnostics contain nonfatal warnings. -/
def completion (valid fatal : Bool) (count : U64) (published : Bool) : Option (List Event) := do
  events valid (← sideReports) (← veto fatal count) published

theorem completion_eq (valid fatal : Bool) (count : U64) (published : Bool) :
    completion valid fatal count published = some
      (if !valid then [.validate,.failure]
       else if fatal && count != 0#u64 then [.validate,.reports,.warnings,.veto,.failure]
       else [.validate,.reports,.warnings,.publish,if published then .success else .failure]) := by
  simp [completion, sideReports_ok, veto_eq, paths]

theorem noDependency {valid fatal count published w}
    (run : completion valid fatal count published = some w) : Event.dependency ∉ w := by
  rw [completion_eq] at run
  cases Option.some.inj run
  split
  · simp
  split
  · simp
  cases published <;> simp

#print axioms sideReports_ok
#print axioms veto_eq
#print axioms completion_eq
#print axioms noDependency
end DriverProductionOutcome
