import LinkReferenceEntityLink

/-! A producer can choose a different address for an empty range.
Check a single convention across the image, including stripped files. -/
namespace LinkReference.EmptyArrays
open LinkObjects LinkPlan Relr.Elf

def requested (r : Request) : Bool := Id.run do
  let .ok ms := r.members | return false
  let .ok (i,parts,_) := decodeWith r.regular ms r.options .reference | return false
  return (Boundaries.missing r i parts).any fun s => (Boundaries.marker? s).isSome

/-- Confirm both ends of the inferred gap against the recovered
layout. No symbol value in the candidate supplies the gap length. -/
def startsAtText (j : Job) (xs : List Boundaries.Symbol) (b : ByteArray) (l : Layout) := Id.run do
  let ps := loads b
  let some h := ps.find? (fun p => p.segment.kind == 1 && p.flags &&& 1 != 0) | return false
  let base := h.segment.vaddr
  let start := base + textOffset j.parts
  let init := initial j.parts
  let text := textParts j.parts
  let anchors := xs.filterMap fun s => match s.kind with
    | .empty z => some (value ps z)
    | _ => none
  return !init.isEmpty && !anchors.isEmpty && anchors.all (· == start) &&
    (Packing.place base init []).all (fun x => (atId l x.part.block.id).address == x.addr) &&
    text.any (fun p => (atId l p.block.id).address == start) &&
    text.all (fun p => (atId l p.block.id).address ≥ start)

def afterInit (r : Request) (b : ByteArray) (stripped : Bool) : ResultOf Layout := do
  let q := {r with arrayAnchor := .afterInit}
  let p ← Boundaries.resolve q (some (loads b))
  need (!(initial p.job.parts).isEmpty) "no leading .init"
  let l ← Entities.audit q b stripped
  need (startsAtText p.job p.supplied b l) "invalid .text anchor"
  return l

def audit (r : Request) (b : ByteArray) (stripped : Bool) : ResultOf Layout :=
  match Entities.audit r b stripped with
  | .ok l => .ok l
  | .error e =>
    if Stripped.bounded b && requested r then
      match Entities.audit {r with arrayAnchor := .data} b stripped with
      | .ok l => .ok l
      | .error _ =>
        match Entities.audit {r with arrayAnchor := .header} b stripped with
        | .ok l => .ok l
        | .error _ =>
          match afterInit r b stripped with
          | .ok l => .ok l
          | .error _ => .error e
    else .error e

end LinkReference.EmptyArrays
