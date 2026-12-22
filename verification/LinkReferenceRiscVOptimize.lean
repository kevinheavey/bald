import LinkReferenceRelaxSearch
import LinkReferenceRiscVRelax

/-! Exact RV64 instruction selection. Search the product of all eligible
widths, including the original instructions. Recompute mandatory alignment
for each layout. A bound using the shortest remaining instructions lets
a successful all-short plan rule out the entire rest of the tree. -/
namespace LinkReference.RiscV
open Arch LinkObjects LinkPlan RelaxSearch

/-- Total bytes in live input contributions, including reserved GOT
storage. Segment and inter-section gaps are a separate layout policy. -/
def footprint (j : Job) := (j.parts.map Part.size).sum

structure Solution where
  choices : List Edit
  edits : List Edit
  output : Job

abbrev Solve := List Edit → ResultOf Solution

def Edit.alternatives (e : Edit) : List (Option Edit) :=
  if e.kept == 2 && e.site.width == 8 then [some e,some {e with kept := 4},none]
  else if e.kept == 0 && compressible e.site && e.site.width > 2 then
    [some e,some {e with kept := 2, lows := []},none]
  else [some e,none]

/-- The final list is accumulated in address order regardless of RELA order. -/
def ordered (available : List Edit) :=
  available.mergeSort fun a b => a.site.owner > b.site.owner ||
    (a.site.owner == b.site.owner && a.site.offset ≥ b.site.offset)

def separate (a b : Fixup) :=
  a.owner ≠ b.owner ∨ a.offset + a.width ≤ b.offset

instance (a b : Fixup) : Decidable (separate a b) := by unfold separate; infer_instance

def forecast (rows : List Fixup) (es : List Edit) :=
  rows.foldl (fun acc r => padEdit acc r :: acc) es

def Solution.score (s : Solution) : Score := (saving s.edits, saving s.choices)

def widths (solve : Solve) (rows : List Fixup) : Problem Edit Solution :=
  let disjoint := decide (rows.Pairwise separate)
  {options := Edit.alternatives
   run := fun es => (solve es).toOption
   score := Solution.score
   limit := fun remaining acc =>
     if disjoint then
       let es := remaining ++ acc
       some (saving (forecast rows es), saving es)
     else none}

/-- If no layout works, report the encoder's diagnostic for the original
instruction widths. This also covers an empty set of optional edits. -/
def optimizeFrom (solve : Solve) (rs : List Fixup) (available : List Edit) : ResultOf Solution :=
  match (widths solve (padRows rs)).maximize (ordered available) with
  | some s => .ok s
  | none => .error (match solve [] with
    | .error reason => reason
    | .ok _ => "no feasible RISC-V layout")

end LinkReference.RiscV
