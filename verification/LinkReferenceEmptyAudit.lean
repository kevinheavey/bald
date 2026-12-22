import LinkReferenceEntityLink

/-! A producer can choose a different address for an empty range.
Check a single convention across the image, including stripped files. -/
namespace LinkReference.EmptyArrays
open LinkObjects LinkPlan Relr.Elf

def requested (r : Request) : Bool := Id.run do
  let .ok ms := r.members | return false
  let .ok (i,parts,_) := decodeWith r.regular ms r.options .reference | return false
  return (Boundaries.missing r i parts).any fun s => (Boundaries.marker? s).isSome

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
        | .error _ => .error e
    else .error e

end LinkReference.EmptyArrays
