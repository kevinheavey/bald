import DriverQuietReportsMir
import Control_bald_elf_archive_prepare
import Control_bald_elf_reports
import Control_bald_elf_symbol_trace
import Control_bald_timing

/-! Only returning executions of the generated functions can give an answer.
We specify the complete call logs, so adding a call changes the statement
even if it returns the same value. -/
namespace DriverQuietReports
open Mir Control_bald_elf_archive_prepare Control_bald_elf_reports
open Control_bald_elf_symbol_trace Control_bald_timing
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def isSomeCall := "core::option::{core::option::Option<T>}::is_some"
def isEmptyCall := "core::slice::{[T]}::is_empty"
def newVec := "alloc::vec::{alloc::vec::Vec<T>}::new"
def visitCall := "bald_elf_symbol_trace::visit"
def enabledCall := "bald_timing::{bald_timing::Timer}::enabled"
def invoke := "TraitClause0::call_once"

def reportArgs (trace : UInt8) (why stats count : Bool) : Env :=
  [("_2.trace", .byte trace), ("_2.why_extract", .opt why),
   ("_2.archive_stats", .opt stats), ("_2.count_symbols", .bit count)]

def writeExtractionReports (trace : UInt8) (why stats count : Bool) :=
  run fn_write data_fn_write leaf 10 (reportArgs trace why stats count)

theorem empty_counts :
    writeExtractionReports 0 false false false =
      some (.okCounts [], [isSomeCall, newVec]) := by rfl

/-- The filter on entry in the timer closure short-circuits before
undefined.iter() when why_extract is absent. -/
def entryTest (why : Bool) :=
  run fn_entry data_fn_entry leaf 4 [("_1.0", .opt why), ("_2.0", .entry)]

theorem entry_off : entryTest false = some (.bit false, [isSomeCall]) := by rfl

def commandLine (requested : List String) (lld : Bool) :=
  run fn_command data_fn_command leaf 7 [("_1", .names requested), ("_3", .bit lld)]

theorem command_gnu (names : List String) : commandLine names false = some (.okUnit, []) := by
  rfl

def visit (requested : List String) :=
  run fn_visit data_fn_visit leaf 5 [("_4", .names requested)]

theorem visit_empty : visit [] = some (.unit, [isEmptyCall]) := by rfl

def fromReport : Dispatch
  | "bald_elf_symbol_trace::visit", [.par, .units, .live, .names xs, .roots, .opt false, .printer] =>
    visit xs
  | _, _ => none

def report (requested : List String) :=
  run fn_report data_fn_report fromReport 2
    [("_1", .par), ("_2", .units), ("_3", .live), ("_4", .names requested),
     ("_5", .roots), ("_6", .opt false)]

theorem report_empty : report [] = some (.unit, [visitCall, isEmptyCall]) := by rfl

def enabled (print trace : Bool) :=
  run fn_enabled data_fn_enabled leaf 3 [("(*_1).print", .bit print), ("(*_1).trace", .bit trace)]

theorem enabled_eq (print trace : Bool) :
    enabled print trace = some (.bit (print || trace), []) := by cases print <;> rfl

def timerCalls (print trace : Bool) (job : Answer) : Dispatch
  | "bald_timing::{bald_timing::Timer}::enabled", [.timer] => enabled print trace
  | "TraitClause0::call_once", [.job, .unit] => job
  | _, _ => none

def exclude (print trace : Bool) (job : Answer) :=
  run fn_exclude data_fn_exclude (timerCalls print trace job) 5 [("_1", .timer), ("_2", .job)]

def phase (print trace : Bool) :=
  run fn_phase data_fn_phase (timerCalls print trace none) 4 [("_1", .timer)]

/-- For a disabled timer the callback is invoked exactly once, with its
result and log propagated. The projection also propagates failure. -/
theorem exclude_once (job : Answer) :
    exclude false false job =
      job.map (fun (v, log) => (v, enabledCall :: invoke :: log)) := by
  rcases job with _ | ⟨v, log⟩ <;> rfl

theorem phase_off : phase false false = some (.unit, [enabledCall]) := by rfl

#print axioms empty_counts
#print axioms entry_off
#print axioms command_gnu
#print axioms visit_empty
#print axioms report_empty
#print axioms enabled_eq
#print axioms exclude_once
#print axioms phase_off
end DriverQuietReports
