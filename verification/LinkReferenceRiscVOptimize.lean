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

/-- A fixed destination limits how far an earlier instruction can
move a transfer. Bounds on the offset are inclusive. -/
structure Window where
  site : Fixup
  early : Nat
  late : Nat
  first : Int
  last : Int

def Window.owner (w : Window) := w.site.owner
def Window.offset (w : Window) := w.site.offset

def controlSpan (code : Nat) : Nat :=
  match code with
  | 16 => 4096
  | 17 => 1048576
  | 44 => 256
  | 45 => 2048
  | _ => 0

/-- All four control fields count halfwords. The largest positive
displacement is span minus two. A loose bound by one byte would
still admit exponentially many ties at this endpoint. -/
def Window.low (w : Window) := w.first - controlSpan w.site.code + 2 - w.late

def Window.high (w : Window) := w.last + controlSpan w.site.code - w.early

/-- Check only the placement estimates. The instruction encoder
checks the actual displacement, independently of these estimates. -/
def Window.located (w : Window) (j placed : Job) (l : Layout) (edits : List Edit) :=
  let base := (atId l w.owner).address
  let dest := branchTarget placed (moveFixup j edits w.site) l
  decide (w.early ≤ base ∧ base ≤ w.late ∧ w.first ≤ dest ∧ dest ≤ w.last)

def Window.fits (w : Window) (edits : List Edit) : Bool :=
  let x := shift edits w.owner w.offset
  decide (w.low ≤ ↑x ∧ ↑x ≤ w.high)

/-- A narrowed JAL must still satisfy the wider signed range. Allow
for every possible shift of an external label and both placements
of its contribution. Skip unconstrained offsets entirely. -/
def windows (j : Job) (rs : List Fixup) : List Window := Id.run do
  if !rs.any (·.relax) then return []
  let ids := j.absoluteIds
  let fixed := rs.filterMap fun r => do
    guard ([16,17,44,45].contains r.code)
    let d ← r.winner j
    guard (d.sectionId != r.owner && (ids.contains d.sectionId ||
      j.parts.any (·.block.id == d.sectionId)))
    return (r,d.sectionId,(d.value : Int) + r.addend)
  if fixed.isEmpty then return []
  let some (early,late) := placementBounds j rs | return []
  return fixed.filterMap fun (r,id,dest) => do
    let first := dest + (atId early id).address - room rs id
    let last := dest + (atId late id).address
    let w : Window := ⟨r,(atId early r.owner).address,(atId late r.owner).address,first,last⟩
    guard (0 < w.low || w.high < (r.offset : Int))
    return w

def checkLocations (j : Job) (rs : List Fixup) (placed : Job) (edits : List Edit) :=
  let ws := windows j rs
  if ws.isEmpty then true else
    let l := layout placed
    ws.all (·.located j placed l edits)

/-- Forecast the latest and earliest possible offsets using no
remaining edits and every remaining edit. Both include ALIGN. -/
def Window.possible (ws : List Window) (pads : List Fixup) (remaining acc : List Edit) :=
  if ws.isEmpty then true else
    let early := forecast pads (remaining ++ acc)
    let late := forecast pads acc
    ws.all fun w =>
      decide (w.low ≤ ↑(shift late w.owner w.offset) ∧ ↑(shift early w.owner w.offset) ≤ w.high)

def Window.outside (w : Window) (r : Fixup) :=
  !(r.owner == w.owner && r.offset + r.width ≤ w.offset)

/-- A positive lower bound on the final offset caps all savings
before the site together. Outside that prefix allow every available
shortening and the full width of every alignment reservation. -/
def Window.limit (ws : List Window) (pads : List Fixup) (es : List Edit) (upper : Nat) :=
  ws.foldl (fun best w =>
    if w.low ≤ 0 then best else
      min best (w.offset - w.low.toNat + saving (es.filter (w.outside ·.site)) +
        ((pads.filter w.outside).map Fixup.width).sum)) upper

def Solution.score (s : Solution) : Score := (saving s.edits, saving s.choices)

def widths (solve : Solve) (rows : List Fixup) (ws : List Window := []) : Problem Edit Solution :=
  let disjoint := decide (rows.Pairwise separate)
  {options := Edit.alternatives
   run := fun es => (solve es).toOption
   score := Solution.score
   possible := if disjoint then Window.possible ws rows else fun _ _ => true
   limit := fun remaining acc =>
     if disjoint then
       let es := remaining ++ acc
       let net := Window.limit ws rows es (saving (forecast rows es))
       some (net, min net (saving es))
     else none}

/-- If no layout works, report the encoder's diagnostic for the original
instruction widths. This also covers an empty set of optional edits. -/
def optimizeFrom (solve : Solve) (rs : List Fixup) (available : List Edit)
    (ws : List Window := []) : ResultOf Solution :=
  match (widths solve (padRows rs) ws).maximize (ordered available) with
  | some s => .ok s
  | none => .error (match solve [] with
    | .error reason => reason
    | .ok _ => "no feasible RISC-V layout")

end LinkReference.RiscV
