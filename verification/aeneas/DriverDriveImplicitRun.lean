import DriverDriveImplicitPaths
import DriverDriveSitesOperands

/-! Partial normal execution. Outer none always means unsupported, never
a successful Rust None. The small library semantics used below are empty
iteration/retain, clear, Option and successful Try. No script callback is
interpreted. Each operation requires the complete path certificate for
its arguments, writes and exits. The frame is at the MIR projection level,
assuming ordinary borrows, cache getters and normal temporary drops. -/
namespace LinkReference.Equivalence.DriverDriveImplicit
open Aeneas.Control Data
open Control_bald_args_script Control_bald_fast_relink_probe Control_bald_elf_driver

set_option maxRecDepth 8192

/-- Inputs at link_full bb61. Unit erases contents of scripts and script
options, preserving list length and presence. C and E observe both argument
records, U the raw units, H the layout handle and X the transaction. -/
structure Entry (C E U H X : Type) where
  common : C
  elf : E
  cliOrder : Option Unit
  sections : Option Unit
  scripts : List Unit
  positions : List UInt32
  units : List U
  objectBytes : UInt64
  layout : Option H
  transaction : X
  cachePath : Option String

variable {C E U H X : Type}
local notation "State" => Entry C E U H X

def Fresh (s : State) : Prop :=
  s.scripts = [] ∧ s.cliOrder = none ∧ s.sections = none

/-- Empty iterators have no callbacks to evaluate. Reject any case
requiring the body of a script or order predicate. -/
private def anyEmpty : List Unit → Option Bool
  | [] => some false
  | _ => none

private def retainEmpty : List Unit → Option (List Unit)
  | [] => some []
  | _ => none

def replay (scripts : List Unit) (order : Option Unit) : Option (String × List Unit) := do
  let kept ← retainEmpty scripts
  let ordered ← anyEmpty order.toList
  guard (replayPath data_fn_replay kept.isEmpty ordered)
  let kind ← payload fn_replay 7 "_13"
  return (kind, kept)

theorem replayEmpty : replay [] none = some (replayNone, []) := by
  simp [replay,retainEmpty,anyEmpty,replayReturn.1,replayReturn.2,guard]

/-- A successful replay supplies the Continue payload. Read the boolean
written on the non-Bindings arm. The callee clears only the scripts vector
and returns its own Ok payload directly through the caller's _0. -/
def mutate (s : State) : Option (Option (C × E × Option Unit) × State) := do
  let (kind, _) ← replay s.scripts s.cliOrder
  let some (.use (.bool b)) := Data.at? data_fn_mutate 6 "_13" | none
  guard (mutatePath data_fn_mutate true kind b)
  guard (forPath data_fn_applyFor kind)
  let tag ← payload fn_applyFor 2 "_7"
  guard (tag == optTag false)
  return (none, {s with scripts := []})

theorem mutateEmpty (s : State) (a : s.scripts = []) (b : s.cliOrder = none) :
    mutate s = some (none, s) := by
  have same : {s with scripts := [], cliOrder := none} = s := by rw [← a,← b]
  simp [mutate,a,b,replayEmpty,mutateReturn.2,mutateReturn.1,clearReturn.1,
    clearReturn.2,guard,same]

/-- Record a remove_file *attempt* for the SCRIPTED side file under
the given cache path. Its I/O result is dropped. -/
def mark (path : Option String) (layout : Bool) : Option (Option String) := do
  guard (if path.isSome then removeSide data_fn_mark path.isSome layout
    else noCache data_fn_mark path.isSome)
  return path

theorem markEmpty (path : Option String) : mark path false = some path := by
  cases path <;> simp [mark,guard,markReturn.1,markReturn.2]

/-- For an empty replay, map_or_else calls the closure that borrows both
records from the original configuration. The owned arm is outside this path. -/
def scriptedView (s : State) (scripted : Option (C × E × Option Unit)) :
    Option (C × E × Option Unit) := do
  guard scripted.isNone
  guard (scriptedPath data_fn_scripted && unchangedPath data_fn_unchanged && viewPath data_fn_view)
  return (s.common, s.elf, s.sections)

theorem borrowed (s : State) : scriptedView s none = some (s.common, s.elf, s.sections) := by
  simp [scriptedView,viewReturn.1,viewReturn.2.1,viewReturn.2.2,guard]

/-- bb3 checks the version predicate, bb16 the success of mutate, bb19
the actual returned Option. Only the fallthrough from bb19 bypasses the
entire output comparison and its layout overwrite and discard. bb48
borrows the arguments whose ELF sections feed the veto. -/
def applyScripts (s : State) :
    Option (Option (C × E × Option Unit) × State × Option String) := do
  let version ← anyEmpty s.scripts
  let layout ← anyEmpty s.scripts
  let removal ← mark s.cachePath layout
  let (scripted, after) ← mutate s
  guard (scriptsPath data_fn_scripts version true scripted.isSome)
  let (_, _, sections) ← scriptedView after scripted
  guard (vetoPath data_fn_veto sections.isSome)
  return (scripted, after, removal)

theorem applyEmpty (s : State) (h : Fresh s) :
    applyScripts s = some (none, s, s.cachePath) := by
  simp [applyScripts, mutateEmpty s h.1 h.2.1,h.1,anyEmpty,markEmpty,scriptsReturn.1,
    borrowed,h.2.2,vetoReturn,guard]

/-- Stop at the arguments to append_implied_inputs in link_full bb68.
The reused fullRows check covers the actual bb61 call, Continue payload,
scripted_view call, units move and both borrows to append. -/
def original (s : State) : Option (State × (C × E) × List U × Option String) := do
  let (scripted, after, removal) ← applyScripts s
  guard (DriverDriveSites.fullRows fn_full data_fn_full)
  let (common, elf, _) ← scriptedView after scripted
  return (after, (common, elf), after.units, removal)

theorem originalArgs (s : State) (h : Fresh s) :
    original s = some (s, (s.common,s.elf), s.units, s.cachePath) := by
  simp [original, applyEmpty s h, DriverDriveSites.fullOperands, borrowed, guard]

#print axioms replayEmpty
#print axioms mutateEmpty
#print axioms markEmpty
#print axioms borrowed
#print axioms applyEmpty
#print axioms originalArgs

end LinkReference.Equivalence.DriverDriveImplicit
