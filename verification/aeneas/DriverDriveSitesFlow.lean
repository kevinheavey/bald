import Aeneas.Control.Data

/-! Read the normal CFG itself. Specialize only named environment tests.
Retain *both* successors of Try::branch. Missing blocks, unknown tests,
unwind/abort and exhaustion have no interpretation as a normal return.
Call-site annotations are checked separately against the operand tables. -/
namespace LinkReference.Equivalence.DriverDriveSites
open Aeneas.Control

inductive Flow (α : Type) where
  | invalid
  | ret
  | emit (op : α) (tail : Flow α)
  | branch (passed failed : Flow α)
  deriving DecidableEq, Repr

abbrev Choices := List (Nat × Choice)

def flag (b : Bool) : Choice := .arm (if b then "true" else "false")

def lower {α : Type} (p : Program) (sites : List (Nat × α)) (fixed : Choices) :
    Nat → Nat → Flow α
  | 0, _ => .invalid
  | fuel+1, pc =>
    match p[pc]? with
    | some (some block) =>
      let go := lower p sites fixed fuel
      let tail := match block.exit with
        | .ret => .ret
        | .abort => .invalid
        | .jump n => go n
        | .switch _ cases other =>
          match cases.lookup "core::ops::control_flow::ControlFlow::Continue",
              cases.lookup "core::ops::control_flow::ControlFlow::Break" with
          | some yes, some no =>
            if cases.length = 2 && other.isNone then .branch (go yes) (go no) else .invalid
          | _, _ =>
            match fixed.lookup pc with
            | some (.arm arm) => match cases.lookup arm with
              | some n => go n
              | none => .invalid
            | some .other => match other with
              | some n => go n
              | none => .invalid
            | _ => .invalid
      match sites.lookup pc with
      | some op => .emit op tail
      | none => tail
    | _ => .invalid

/-- Local actions transform registers. A branch reads the outcome of
the preceding invocation. There is no implicit early exit on Err.
The error path must reach the actual residual conversion and return. -/
def Flow.execute {α S : Type} (step : α → S → Option S) (passed : S → Option Bool) :
    Flow α → S → Option S
  | .invalid, _ => none
  | .ret, s => some s
  | .emit op tail, s => (step op s).bind (tail.execute step passed)
  | .branch yes no, s => match passed s with
    | some true => yes.execute step passed s
    | some false => no.execute step passed s
    | none => none

end LinkReference.Equivalence.DriverDriveSites
