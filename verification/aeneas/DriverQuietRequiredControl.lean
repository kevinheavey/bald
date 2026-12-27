import Control_bald_elf_finish_resolution
import Control_bald_elf_finish
import Observe

/-! Local normal control at resolution.rs:573. The only intervening
branch computes shared && !relocatable. The successful diagnosis arm
skips the error handler. Check argument labels separately with --run. -/
namespace DriverQuietRequired
open Aeneas.Control Control_bald_elf_finish_resolution

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def region (shared success : Bool) : View Nat where
  entry := 484
  stop pc := pc == 490 || pc == 559
  emit pc _ := [pc]
  onEdge pc choice :=
    if pc == 485 then
      if choice = .arm (if shared then "true" else "false") then some [] else none
    else if pc == 489 then
      if choice = (if success then .other else .arm "core::result::Result::Err") then some [] else none
    else some []

def path (shared success : Bool) :=
  [484,485,if shared then 486 else 487,488,489,if success then 559 else 490]

theorem resolution (shared success : Bool) (word : List Nat) :
    Returns fn_resolve (region shared success) word ↔ word = path shared success := by
  have t : traces fn_resolve (region shared success) 8 = some [path shared success] := by
    cases shared <;> cases success <;> decide +kernel
  rw [traces_exact t,List.mem_singleton]

#print axioms resolution
end DriverQuietRequired

open DriverQuietRequired Aeneas.Control Control_bald_elf_finish Control_bald_elf_finish_resolution

def main (args : List String) : IO Unit := do
  -- Checked arithmetic introduces one additional local before this region.
  let offset ← match args with
    | ["checked"] => pure 0
    | ["unchecked"] => pure 1
    | _ => throw (IO.userError "expected checked or unchecked")
  let localId := fun (n : Nat) => n - offset
  Observe.require fn_finish [
    (319,s!"_{localId 596} = &(*(*_153).elf)"),(319,s!"_{localId 600} = &_27"),(319,s!"_{localId 599} = &(*_{localId 600})"),
    (319,s!"_{localId 598} ← "),(319,s!"(move _{localId 599})"),(320,s!"_{localId 597} = &(*_{localId 598}) with_metadata(read _{localId 598}.metadata)"),
    (320,s!"_{localId 595} ← bald_dso_selection_policy::required::"),(320,"::new<"),(320,s!"(move _{localId 596}, move _{localId 597})"),
    (353,s!"_{localId 682} = &_{localId 595}"),(353,s!"_{localId 681} = &(*_{localId 682})"),
    (431,s!"_{localId 610} = bald_elf_finish_resolution::resolution::ResolutionRequest"),
    (431,s!"require_defined: move _{localId 681},"),(434,"bald_elf_finish_resolution::resolution::run<"),
    (434,s!"(move _{localId 607}, move _{localId 608}, move _{localId 609}, move _{localId 610})")]
  Observe.require fn_resolve [
    (3,"_13 = copy _4.require_defined"),(484,"_659 = &(*_13)"),
    (484,"_658 ← bald_dso_selection_policy::required::"),(484,"::early<"),(484,"(move _659)"),
    (485,"_657 = &(*_658) with_metadata(read _658.metadata)"),(485,"_661 = copy _9.shared"),
    (486,"_662 = copy _9.relocatable"),(486,"_660 = ~(move _662)"),(487,"_660 = const false"),
    (488,"_644 = bald_undefined_diagnose::UndefinedDiagnosticInputs"),
    (488,"require_defined: move _657, shared: move _660,"),(488,"_671 = copy _644"),
    (488,"_667 = &(*_1)"),(488,"_668 = &(*_3)"),(488,"_670 = &mut _264"),
    (488,"_669 = &two-phase-mut (*_670)"),(488,"_666 ← bald_undefined_diagnose::diagnose_live_undefined<"),
    (488,"(move _667, move _668, move _669, move _671)")]
  for pc in [485,489] do
    let changed ← Observe.swapped fn_resolve pc
    if traces changed (region false true) 8 == some [path false true] then
      throw (IO.userError s!"accepted swapped successors at bb{pc}")
  IO.println "RequiredSymbols operands and both successor mutations passed"
