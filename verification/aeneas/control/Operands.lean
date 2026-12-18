import Aeneas.Control.Data

/-! Checks on the typed writes exported by Aeneas. A site is accepted only
when it has one definition in its basic block. -/
open Aeneas.Control.Data
namespace Observe

abbrev Definition := Nat × String × Rhs

def writes (table : Table) (expected : List Definition) : Bool :=
  expected.all fun (pc, dest, value) => at? table pc dest == some value

def fieldArgs (table : Table) (pc : Nat) (place ty : String) : Option (List Arg) := do
  let some (.construct name none args) := at? table pc place | none
  guard (name == ty)
  return args

def argValue (bindings : List (String × Nat)) : Arg → Option (Scalar × Nat)
  | .int t (.ofNat n) => some (t, n)
  | .copy p t | .move p t => (bindings.lookup p).map (t, ·)
  | _ => none

/-- Replace a unique typed definition while retaining the surrounding graph. -/
def change (t : Table) (edit : Definition) : IO Table := do
  let (pc, dest, value) := edit
  let some old := at? t pc dest | throw (IO.userError s!"ambiguous edit bb{pc} {dest}")
  if old == value then throw (IO.userError s!"ineffective edit bb{pc} {dest}")
  let some (some row) := t[pc]? | throw (IO.userError s!"absent bb{pc}")
  return t.set! pc (some (row.map fun w => if w.place == dest then ⟨dest, value⟩ else w))

def rejectChanges (t : Table) (accept : Table → Bool) (edits : List Definition) : IO Unit := do
  unless accept t do throw (IO.userError "original operand check failed")
  for edit in edits do
    if accept (← change t edit) then throw (IO.userError s!"undetected change {repr edit}")

end Observe
