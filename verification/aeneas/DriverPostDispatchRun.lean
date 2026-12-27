import DriverPostDispatch

namespace DriverPostDispatch
open Aeneas.Control Data Control_bald_elf_finish
open DriverPostEdit (localName entryView entry_paths)
open DriverPostApply (Captured atCall applied pair fresh_pair at_apply)

set_option maxRecDepth 32768
set_option maxHeartbeats 600000

/-- Resolve moves through their actual definitions, rejecting multiple
writers. The lookup starts at Try::branch, not the closure declaration. -/
private def source (t : Table) (pc : Nat) : Arg → Option Rhs
  | .move p .other => at? t pc p
  | _ => none

private def borrow (t : Table) (pc : Nat) (a : Arg) : Option String := do
  let .other p ← source t pc a | none
  return p

def arguments (t : Table) : Option (List String) := do
  let .call branch [result] ← at? t 504 (localName 916) | none
  guard (branch == tryBranch)
  let .call f [receiver, tuple] ← source t 496 result | none
  guard (f == callMut)
  let .construct _ none [par] ← source t 496 tuple | none
  guard ((← borrow t 496 par) == "&(*_1)")
  let ptr ← borrow t 496 receiver
  guard (ptr == ("&mut " ++ localName 897))
  let .construct _ none slots ← at? t 491 (localName 897) | none
  slots.mapM (borrow t 491)

/-- The assignment to replayed reads the result of mapping rank_plan.
Only the absent arm is interpreted. No replay callback is supplied. -/
def planSource (t : Table) : Option String := do
  let .use mapped ← at? t 495 (localName 873) | none
  let .call f [plan, callback] ← source t 493 mapped | none
  guard (f == mapPlan)
  let .construct _ none [par] ← source t 493 callback | none
  guard ((← borrow t 493 par) == "&(*_1)")
  let .use (.move p .other) ← source t 493 plan | none
  return p

theorem origins :
    arguments data_fn_postEdit = some captures ∧
    planSource data_fn_postEdit = some (localName 860) ∧
    at? data_fn_postEdit 492 (localName 918) = some (.use (.copy (localName 275) .bool)) := by
  exact ⟨by kernel_rfl, by kernel_rfl, rfl⟩

variable {R D F E P Q : Type}

/-- Partial observation of the caller at block 491. The common and ELF
fields of a single adjusted LinkArgs have the projection Captured. The
disabled timer and the two disjoint mutable borrows are as in at_apply.
Other fields are read only for provenance. Missing coverage is none. -/
def invoke (F : Type) (slots : List String) (a : Captured) (r : R) (d : D) :
    Option (List F × R × D) := do
  guard (slots[1]? == some "&(*(*_153).common)" && slots[2]? == some "&(*(*_153).elf)")
  guard (slots[6]? == some "&uniq (*_6)")
  guard (slots[12]? == some ("&mut " ++ localName 602))
  guard (slots[13]? == some ("&mut " ++ localName 601))
  applied F a r d

/-- Follow the serial switch, Option::map, replacement and FnMut.
The old replayed value must be absent at the conditional drop. -/
def serialCall (args : Option (List String)) (switch : Option Rhs) (fromPlan : Option String)
    (F : Type) (serial : Bool) (rank : Option P) (old : Option Q)
    (a : Captured) (r : R) (d : D) : Option (Option Q × List F × R × D) := do
  let slots ← args
  let .use (.copy serialPlace .bool) ← switch | none
  guard (serialPlace == localName 275 && serial)
  guard ((← fromPlan) == localName 860)
  let none := rank | none
  let none := old | none
  return (none, ← invoke F slots a r d)

def run (t : Table) (F : Type) (serial : Bool) (rank : Option P) (old : Option Q)
    (a : Captured) (r : R) (d : D) :=
  serialCall (arguments t) (at? t 492 (localName 918)) (planSource t) F serial rank old a r d

theorem absent (a : Captured) (r : R) (d : D) :
    run data_fn_postEdit F true (none : Option P) (none : Option Q) a r d =
      (applied F a r d).map (none, ·) := by
  rw [run, origins.1, origins.2.2, origins.2.1]
  exact (show ∀ x : Option (List F × R × D),
    (do return ((none : Option Q), ← x)) = x.map (none, ·) by
      intro x; cases x <;> rfl) (applied F a r d)

/-- Select the post-apply observation from the actual returned result.
An unsupported MIR path is not a Rust error. -/
def after (result : Except E (List F)) (replayed : Option Q) :=
  traces fn_postEdit (entryView result.isOk replayed.isSome) 8

theorem residual (e : E) (q : Option Q) :
    after (.error e : Except E (List F)) q = some [[504,505,1801]] ∧
    at? data_fn_postEdit 1801 (localName 931) = some (.use (.move
      ("(" ++ localName 916 ++ " as variant core::ops::control_flow::ControlFlow::Break)._0") .other)) ∧
    at? data_fn_postEdit 1801 (localName 932) = some (.use (.move (localName 931) .other)) ∧
    at? data_fn_postEdit 1801 "_0" = some (.call
      "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual"
      [.move (localName 932) .other]) := by
  refine ⟨?_, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
  rw [after, entry_paths]
  rfl

def resume (x : Option Unit × List F × R × D) :=
  (after (.ok x.2.1 : Except Unit (List F)) x.1).map fun path => (path, x.2)

private theorem reached (x : List F × R × D) :
    resume (none, x) = some ([[504,505,506,507,508,520]], x) := by
  rw [resume, after, entry_paths]
  rfl

/-- The same successful return, including both borrowed values, is
transported to the no-replay entry to edit_stabs. -/
def toEdit (F : Type) (a : Captured) (r : R) (d : D) :=
  (run data_fn_postEdit F true (none : Option Unit) (none : Option Unit) a r d).bind resume

private theorem liftResult (x : Option (List F × R × D)) :
    (x.map (none, ·)).bind resume =
      x.map (fun y => ([[504,505,506,507,508,520]], y)) := by
  cases x with
  | none => rfl
  | some y => rw [Option.map_some, Option.bind_some, reached, Option.map_some]

private theorem transport (a : Captured) (r : R) (d : D) :
    toEdit F a r d = (applied F a r d).map
      (fun x => ([[504,505,506,507,508,520]], x)) := by
  rw [toEdit, absent, liftResult]

theorem quiet (F : Type) (a : Captured) (r : R) (d : D)
    (common : a.no_define_common = false) (names : a.why_live = [])
    (counts : a.print_symbol_counts = none) (icf : a.icf = none) :
    toEdit F a r d = some ([[504,505,506,507,508,520]], [], r, d) := by
  rw [transport, at_apply a r d common names counts icf]
  rfl

theorem direct (F : Type) (r : R) (d : D) :
    traces fn_postEdit (serialView true) 10 = some [[491,492,493,494,495,496,497,504]] ∧
    (atCall pair).executable = true ∧ (atCall pair).lld = false ∧ (atCall pair).gc = false ∧
    (atCall pair).icf = none ∧
    toEdit F pair r d = some ([[504,505,506,507,508,520]], [], r, d) := by
  obtain ⟨ex,gnu,gc,ok⟩ := fresh_pair (F := F) r d
  refine ⟨dispatch_paths true, ex, gnu, gc, DriverPostApply.pair_flags.2.2.1, ?_⟩
  rw [transport, ok]
  rfl

#print axioms origins
#print axioms absent
#print axioms residual
#print axioms quiet
#print axioms direct
end DriverPostDispatch
