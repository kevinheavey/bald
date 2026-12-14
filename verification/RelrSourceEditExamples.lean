import RelrSourceEditOptimal

/-!
Enumerate every ordered pair of four-slot states in a mixed table.
At each slot a trit denotes a fixed word, zero addend, or minus one.
A removed implicit relocation exposes the old stored addend. Removing
an explicit one instead exposes an unrelated initial word.
-/
open Relr Relr.Mixed Relr.History Relr.SourceEdit

private def positions := [4096, 4105, 4120, 4137]

private def layout : Dual.Layouts :=
  ⟨⟨[⟨1, 0, 4096, 1024, 1024⟩], 1024, 4168, 4184, positions⟩, 4200, 4216, ⟨64,96⟩⟩

private def trit (n i : Nat) := n / (3^i) % 3

private def word (kind : Nat) := if kind = 1 then 0 else 2^64-1

private def raw (old i : Nat) :=
  if i % 2 = 0 ∧ trit old i ≠ 0 then word (trit old i) else 101+i

private def start (old : Nat) : Dual.Plan :=
  let live := (List.range 4).filter fun i => trit old i != 0
  let packed := (live.filter fun i => i%2 == 0).map fun i => positions[i]!
  let rows := (live.filter fun i => i%2 == 1).map fun i => (positions[i]!, word (trit old i))
  let initial := fun a => match positions.indexOf a with
    | 0 => raw old 0 | 1 => raw old 1 | 2 => raw old 2 | 3 => raw old 3 | _ => 0
  ⟨⟨packed,0,initial,true⟩,rows⟩

private def request (old new : Nat) : Request :=
  let fields := [3,2,1,0].map fun i =>
    let value := trit new i
    if value = 0 then Field.mk positions[i]! .fixed (raw old i)
    else Field.mk positions[i]! (if i%2 = 0 then .implicit else .explicit) (word value)
  let n := fun j => ([0,1,2,3].filter (fun i => i%2 == j && trit new i != 0)).length
  ⟨fields, 4352, 8 * n 0, 4608, 24 * n 1⟩

private def test (old new : Nat) : IO Unit := do
  let p := start old
  let x := request old new
  let chosen := Delta.incoming p x
  let changed := [3,2,1,0].filter fun i => trit new i != 0 && trit old i != trit new i
  unless chosen.map Record.site == changed.map (fun i => positions[i]!) do
    throw (IO.userError s!"wrong incoming rows at {old} to {new}")
  let step := fun y => Dual.predict layout p (Delta.edit p y)
  let (q,report) := step x
  unless report == .both x.relrCapacity x.relaCapacity &&
      (x.fields.map Field.site).map (Pipeline.expected q 417) == Elf.signature 8 417 x.fields do
    throw (IO.userError s!"wrong publication at {old} to {new}")
  unless (Delta.incoming q x).isEmpty do
    throw (IO.userError s!"repeated request still changing records at {old} to {new}")
  if x.relrCapacity > 0 then
    let attempt := step {x with relrCapacity := x.relrCapacity-1}
    unless attempt.2 == .leftRefused .tooLarge && attempt.1.actions == p.actions do
      throw (IO.userError "short packed reservation")
  if x.relaCapacity > 0 then
    let attempt := step {x with relaCapacity := x.relaCapacity-1}
    unless attempt.2 == .rightRefused && attempt.1.actions == p.actions do
      throw (IO.userError "short explicit reservation")

def main : IO Unit := do
  for old in [:81] do
    for new in [:81] do test old new
  IO.println "Checked 6561 source deltas, 6561 repeated requests and 11664 short reservations"
