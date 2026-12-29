import MachoLinkImageHeader
import MachoLinkImageOpcode
import MachoLinkImageTrie
import MachoLinkImageSymbols

/-! Read a finished image. -/
namespace MachoLink.Image
open CoreLink

/-- The tables that S_INIT_FUNC_OFFSETS sections hold: offsets of functions
from the header, to be called in order. -/
private def offsets (b : ByteArray) (v : View) : Result (List Nat) := do
  let tables ← (v.sections.toList.filter (·.type == 0x16)).mapM fun s => do
    require (s.size%4 = 0 && s.offset+s.size ≤ b.size) s!"{s.name} has size {s.size}"
    (List.range (s.size/4)).mapM fun i => do return v.base+(← field b (s.offset+4*i) 4)
  return tables.flatten

def optional (t : Option α) (f : α → Result β) (none : β) : Result β :=
  match t with
  | some t => f t
  | .none => .ok none

/-- The exports with the names spelled out. -/
def listed (es : List (List UInt8 × Terminal)) : Array Export :=
  (es.map fun e => ⟨letters e.1,e.2.target,e.2.weak⟩).toArray

/-- Read the tables that the load commands mention. -/
def tables (b : ByteArray) (d : Draft) : Result View := do
  let v := d.view
  let s := d.sources
  let exports ← label "exports" (optional s.exports (exports b v.base) [])
  let chained ← label "chained fixups" (optional s.chains (chains b v) #[])
  let rebased ← label "rebases" (optional s.rebase (rebases b v) #[])
  let bound ← label "bindings" (optional s.bind (bindings b v .plain) ([],[]))
  let weak ← label "weak bindings" (optional s.weak (bindings b v .weak) ([],[]))
  let lazy ← label "lazy bindings" (optional s.lazy (bindings b v .lazy) ([],[]))
  let (symbols,places) ← label "symbols" (symbols b v s)
  let indirect ← label "indirect symbols" (indirect b s symbols places)
  let initializers ← label "initializers" (offsets b v)
  return { v with
    pointers := chained ++ rebased ++ bound.1 ++ weak.1 ++ lazy.1
    strong := weak.2
    exports := listed exports
    symbols, indirect
    initializers := v.initializers ++ initializers }

def read (b : ByteArray) : Result View := do tables b (← label "load commands" (header b))

end MachoLink.Image
