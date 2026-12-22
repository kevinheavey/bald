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

/-- A fixed field can still invalidate a stable set. Try the original
widths, then admit individual shortenings only after revalidation. -/
def widths (base : Backend) (j : Job) (rs : List Fixup) : ResultOf Solution := do
  let all := ordered (rs.filterMap (candidate j rs base.mayUseGP))
  let check := solve base.ialign j rs
  if let .ok es := widenAll j rs all then
    if let .ok s := check es then return s
  let mut best ← check []
  for e in all do
    for o in e.alternatives do
      let some a := o | continue
      if let .ok s := check (a :: best.choices) then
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
