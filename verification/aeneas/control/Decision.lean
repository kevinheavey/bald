import Observe

/-! Exhaustive checks of finite decisions in extracted control flow. Each bit
denotes a named Rust test or one outcome of an external operation. Keep
numeric tests separate from the functions that compute their thresholds. -/
open Aeneas.Control
namespace Observe

abbrev Bits := Nat → Bool

def arm (flag : Bool) (yes no : String) := if flag then yes else no
def residual (failed : Bool) := arm failed "Break" "Continue"

-- Require the indicated branch to affect the decision in at least one case.
-- Try reversing the actual successors with labels and assumptions unchanged.
def sequences {E : Type} [DecidableEq E] [Repr E]
    (name : String) (p : Program) (bits : Nat)
    (query : Bits → Choices) (answer : Bits → List E)
    (sites : List (Site E)) (r : Region := {}) (sensitive : List Nat := []) :
    IO Unit := do
  let region := fun (b : Bits) => { r with choices := [query b] }
  let cases : List (Nat × Bits) := (List.range (2^bits)).map fun n => (n, fun k => n.testBit k)
  for (n, b) in cases do
    check s!"{name} case {n}" p [answer b] sites [] (region b)
  for pc in sensitive do
    let changed ← swapped p pc
    unless cases.any (fun (_, b) =>
      match words changed (region b) sites [] with
      | none => true
      | some ws => !same ws [answer b]) do
      throw (IO.userError s!"{name} insensitive to reversed successors at bb{pc}")

def decisions {E : Type} [DecidableEq E] [Repr E]
    (name : String) (p : Program) (bits : Nat)
    (query : Bits → Choices) (answer : Bits → E)
    (sites : List (Site E)) (r : Region := {}) (sensitive : List Nat := []) :
    IO Unit :=
  sequences name p bits query (fun b => [answer b]) sites r sensitive

end Observe
