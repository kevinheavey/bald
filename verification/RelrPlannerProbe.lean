import IndexedList
import RelrPlannerMir

open Relr.Planner

def main : IO Unit := do
  let top := 2^64 - 1
  let cases : List (Nat × Nat) :=
    [(9,2), (0,0), (5,8), (0,4), (5,1), (4,1),
     (top-3,10), (13,1), (2,2), (20,2), (top,1), (0,1)]
  let addresses := List.range 23 ++ List.range' (top - 4) 5
  for mask in [:2^cases.length] do
    let rs := cases.indexed.filterMap fun (i, (start, size)) =>
      if mask.testBit i then some (Range.mk start size false) else none
    let spans := index [⟨false, rs⟩]
    let bounds := String.join (spans.map fun x => s!"{x.first}:{x.last} ")
    let hits := String.join (addresses.map fun a => if contains spans a then "1" else "0")
    IO.println (bounds ++ "|" ++ hits)
