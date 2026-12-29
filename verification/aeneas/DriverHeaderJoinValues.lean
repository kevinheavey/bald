import DriverHeaderJoin

/-! Interpret the constructor slice for the static GNU route.
The payload type can carry arbitrary section, segment, ID and metadata
values. We only observe presence for dynamic info and length for notes.
No computation of page policy, PHDR count or placement is assumed here
beyond supplying the inputs and the stated call result. -/
namespace DriverHeaderJoin

inductive Cell (α : Type) where
  | flag (b : Bool)
  | word (n : Nat)
  | payload (x : α)
  | slot (x : Option Nat)
  | items (xs : List α)

open Cell

/-- The parts of the prepared state allowed to vary independently.
The metadata payload includes both gnu_property and sframe. -/
structure Prepared (α : Type) where
  sections : List α
  order : List α
  pointer : Nat
  metadata : α
  segments : List α
  address : Nat
  offset : Nat
  size : Nat
  phnum : Nat
  spare : Nat
  stackExec : Bool
  phdr : Bool

variable {α : Type}

/-- FinishInputs with GNU x86-64 options, no script headers, no
interpreter, frame header, TLS, dynamic info or note groups. False at
optional payloads records absence. The architecture is a caller value. -/
def inputs (p : Prepared α) (arch : α) (stack : Option Nat) : Place → Option (Cell α)
  | [2,3,2] | [2,3,0,22] | [2,3,0,23] | [2,3,0,24] => some (.flag false)
  | [2,3,1,1] => some (.payload arch)
  | [2,3,1,2] => some (.word 62)
  | [2,3,0,21] => some (.slot stack)
  | [2,6,0,1] => some (.items p.sections)
  | [2,6,0,2] => some (.items p.order)
  | [2,6,1] => some (.payload p.metadata)
  | [2,6,8,3] | [2,6,2,10] | [2,6,2,11] | [2,6,2,17] | [2,6,6] => some (.flag false)
  | [2,6,2,18] => some (.word p.pointer)
  | [2,6,7,1] => some (.word 4096)
  | [2,6,7,2] => some (.items [])
  | [2,6,7,3] => some (.flag false)
  | [2,6,7,4] => some (.flag p.phdr)
  | [2,6,7,5] => some (.word p.phnum)
  | [2,6,7,6] => some (.word p.spare)
  | [2,6,7,7] => some (.items p.segments)
  | [2,6,7,9] => some (.word p.address)
  | [2,6,7,10] => some (.word p.offset)
  | [2,6,7,11] => some (.word p.size)
  | [2,6,7,12] => some (.flag p.stackExec)
  | _ => none

def output (read : Place → Option (Cell α)) (trace : List Place) (segs : Place)
    (align : Nat) (after : List α) : Option (List (Cell α)) :=
  (trace.take 26).mapM fun loc =>
    match loc with
    | [276] => some (.flag false)
    | [133] => some (.items [])
    | [144] => some (.word align)
    | _ => if loc == segs then some (.items after) else read loc

/-- The call to stated is specialized to the caller's choice of asked.
Update the borrowed place, not an independently supplied output field.
Option.map on None and collect after map on [] invoke no callbacks. -/
def run (ms : Moves) (rs : Records) (read : Place → Option (Cell α))
    (stated : List α → Nat → Bool → α → Option (Nat × List α)) : Option (List (Cell α)) := do
  let trace ← project ms rs
  let [info,groups,segs,page,unpaged,arch] := trace.drop 26 | none
  let .flag false ← read info | none
  let .items [] ← read groups | none
  let .items before ← read segs | none
  let .word bytes ← read page | none
  let .flag single ← read unpaged | none
  let .payload target ← read arch | none
  let (align,after) ← stated before bytes single target
  output read trace segs align after

set_option maxRecDepth 4096 in
/-- In the named field order of `fields`, followed by the entire
metadata. Covers arbitrary RELRO triples, stack pairs and counts. -/
theorem staticFields (p : Prepared α) (arch : α) (stack : Option Nat)
    (stated : List α → Nat → Bool → α → Option (Nat × List α))
    (last : List α) (pages : stated p.segments 4096 false arch = some (4096,last)) :
    run moves records (inputs p arch stack) stated = some
      [flag false, payload arch, word 62, flag false,
       items p.sections, items p.order, flag false, flag false, flag false, word p.pointer,
       flag false, word p.address, word p.offset, word p.size,
       items last, word p.phnum, word p.spare, flag p.stackExec, slot stack,
       flag false, flag false, flag false, flag p.phdr, word 4096, items [], payload p.metadata] := by
  unfold run
  rw [constructor]
  change (stated p.segments 4096 false arch).bind
    (fun result => output (inputs p arch stack) origins (image 7) result.1 result.2) = _
  rw [pages]
  rfl

#print axioms staticFields
end DriverHeaderJoin
