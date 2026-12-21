import LinkReferenceScriptData
import LinkReferenceSectionNames

/-! A script can emit a word referring to a live linker boundary. Decode
the inputs before those words exist, then bind the boundary using the
layout with the words in place. No provisional value is emitted. -/
namespace LinkReference.ScriptData
open LinkObjects

def initial (r : Request) : ResultOf Job := do
  match input r with
  | .ok j => return j
  | .error why =>
    let (i,ps,_) ← decodeWith r.regular (← r.members) r.options .reference
    let xs := Boundaries.missing r i ps
    let edges := SectionBounds.requests r.options i ps
    if xs.isEmpty && edges.isEmpty then throw why
    let active := SectionBounds.active r i ps edges
    let ignored := edges.filter fun e => !active.any fun a => e.name.bytes == a.name.bytes
    let trial := SectionBounds.supply r ignored (active.map SectionBounds.trial)
    input (Boundaries.supply trial xs [])

def prepare (r : Request) (external : Option Nat) (resolve : Request → ResultOf Job) :=
  let observe := fun req => match input req with
    | .ok j => .ok j
    | .error _ => resolve req
  materialize 62 0 r.options external r (append r) observe (initial := initial)

end LinkReference.ScriptData
