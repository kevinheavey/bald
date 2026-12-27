import Aeneas.Control.Data

/-! A certificate consists of ordered ULLBC operand rows, starting at
the supplied block. Check each row AND the actual transfer to the next
one. Switches consume the next observed discriminant, including the
operand it belongs to. No unobserved branch, skipped block, missing row,
abort, or unconsumed answer can certify a return. Normal drops and
library operations are interpreted on their normal-return paths. -/
namespace DriverPcFinalBin
open Aeneas.Control Aeneas.Control.Data

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev Answers := List (Test × String)
abbrev Path := List (Nat × List Write)

def bit (x : String) (b : Bool) : Test × String :=
  (.value ("move " ++ x), if b then "true" else "false")

def tag (x label : String) : Test × String := (.variant x, label)
def opt (x : String) (present : Bool) :=
  tag x ("core::option::Option::" ++ if present then "Some" else "None")
def branch (x : String) (ok : Bool) :=
  tag x ("core::ops::control_flow::ControlFlow::" ++ if ok then "Continue" else "Break")

/-- Avoid reducing the large left-associated append tree in the kernel.
This view computes exactly the same lookups, by Array.getElem?_append. -/
structure Book where
  size : Nat
  fetch : Nat → Option (Option Block)

def book (p : Program) : Book := ⟨p.size,fun i => p[i]?⟩

def join (p q : Book) : Book :=
  ⟨p.size + q.size, fun i => if i < p.size then p.fetch i else q.fetch (i - p.size)⟩

theorem book_append (p q : Program) : book (p ++ q) = join (book p) (book q) := by
  simp only [book,join,Array.size_append,Array.getElem?_append]
  rfl

def verify (p : Book) (t : Table) (stop : Option Nat) : Path → Nat → Answers → Bool
  | [], pc, tests => stop == some pc && tests.isEmpty
  | (i,row) :: tail, pc, tests =>
    if pc != i || !decide (t.row? pc = some row) then false else
    match (p.fetch pc).join with
    | none => false
    | some b =>
      match b.exit with
      | .ret => stop.isNone && tail.isEmpty && tests.isEmpty
      | .abort => false
      | .jump n => verify p t stop tail n tests
      | .switch test cases fallback =>
        match tests with
        | [] => false
        | (operand,label) :: more =>
          if test ≠ operand then false else
          match (cases.lookup label).orElse (fun _ => fallback) with
          | none => false
          | some n => verify p t stop tail n more

def accepts (p : Program) (t : Table) := verify (book p) t none

def moves (ns : List Nat) : List Arg := ns.map fun n => .move ("_" ++ toString n) .other
def mv (n : Nat) : Rhs := .use (.move ("_" ++ toString n) .other)
def blanks (start len : Nat) : Path := (List.range' start len).map (·,[])
end DriverPcFinalBin
