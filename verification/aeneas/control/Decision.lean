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

/-- Exchange two named arms of a multiway match. Check that the original
observation holds and that this change breaks it. -/
def rejectExchange {E : Type} [DecidableEq E] [Repr E] (p : Program) (pc : Nat)
    (a b : String) (expected : List (List E)) (sites : List (Site E)) (r : Region) :
    IO Unit := do
  check "match" p expected sites [] r
  let some (some block) := p[pc]? | throw (IO.userError s!"missing bb{pc}")
  let .switch test cases other := block.exit | throw (IO.userError s!"not a switch at bb{pc}")
  let target := fun (s : String) => (cases.filter fun c => label (.arm c.1) == s).map Prod.snd
  let [x] := target a | throw (IO.userError s!"expected one {a} arm")
  let [y] := target b | throw (IO.userError s!"expected one {b} arm")
  let changed := cases.map fun (k,t) =>
    let key := label (.arm k)
    (k, if key == a then y else if key == b then x else t)
  let q := p.set! pc (some { block with exit := .switch test changed other })
  if let some ws := words q r sites [] then
    if same ws expected then throw (IO.userError s!"insensitive to {a} / {b} at bb{pc}")

end Observe
