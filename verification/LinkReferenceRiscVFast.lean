import LinkReferenceRiscV

/-! Optional polynomial RV64 width and GOT selection. Every trial uses
the same full encoder as the exact search. This mode makes no claim of
optimality or completeness. -/
namespace LinkReference.RiscV.Fast
open Arch LinkObjects LinkPlan Relr.Elf

def step (j placed : Job) (edits es : List Edit) := es.filterMap (widen j placed edits)

/-- Widen every invalid choice in one pass. Each retry gives back at
least one byte. Mandatory ALIGN padding does not enter the measure. -/
def widenAll (j : Job) (rs : List Fixup) (es : List Edit) : ResultOf (List Edit) := do
  let edits ← padding j rs es
  let placed ← resize edits j
  let next := step j placed edits es
  if _h : saving next < saving es then return ← widenAll j rs next
  return es
termination_by saving es
decreasing_by exact _h

def fits (ws : List Window) (pads : List Fixup) (es : List Edit) :=
  let edits := forecast pads es
  ws.all (·.fits edits)

/-- Take only one path through the width choices. A fixed branch
can require changing several earlier sites at once. At each site
prefer the shortest form that still leaves a possible completion.
The final placement and all encodings are checked separately. -/
def guided (ws : List Window) (pads : List Fixup) :
    List Edit → List Edit → Option (List Edit)
  | [], acc => if fits ws pads acc then some acc else none
  | e::rest, acc =>
    match e.alternatives.find? (fun o => Window.possible ws pads rest (RelaxSearch.add o acc)) with
    | none => none
    | some o => guided ws pads rest (RelaxSearch.add o acc)

/-- A fixed field can invalidate a stable set. Try a joint assignment
before falling back to original widths and individual shortenings. -/
def widths (base : Backend) (j : Job) (rs : List Fixup) : ResultOf Solution := do
  let all := ordered (candidates j rs base.mayUseGP)
  let check := solve base.ialign j rs
  if let .ok es := widenAll j rs all then
    if let .ok s := check es then return s
  let ws := windows j rs
  let pads := padRows rs
  if !ws.isEmpty && decide (pads.Pairwise separate) then
    if let some es := guided ws pads all [] then
      if let .ok s := check es then return s
  let mut best ← check []
  for e in all do
    for o in e.alternatives do
      let some a := o | continue
      let next := a :: best.choices
      if !ws.isEmpty && !fits ws pads next then continue
      if let .ok s := check next then
        if saving s.edits ≥ saving best.edits then
          best := s
          break
  return best

def attempt (base : Backend) (j : Job) (rs chosen : List Fixup) : ResultOf Job := do
  let (k,fields) ← GotRelax.select j rs chosen
  return (← widths base k fields).output

/-- Try all direct pairs first. If that fails, rebuild the table for
each next bypass while retaining all previously accepted conversions. -/
def select (base : Backend) (j : Job) (rs : List Fixup) : ResultOf Job := do
  let sites := GotRelax.sites base j rs
  let trial := attempt base j rs
  if sites.isEmpty then return ← trial []
  if let .ok out := trial sites then return out
  let mut best ← trial []
  let mut chosen := []
  for r in sites do
    if let .ok out := trial (r :: chosen) then
      if footprint out ≤ footprint best then
        chosen := r :: chosen
        best := out
  return best

def wrap (base : Backend) : Backend := {base with relocate := select base}

end LinkReference.RiscV.Fast
