import LinkReferenceDynamicExceptionObjects

/-! A single input .gcc_except_table can contain live and dead LSDAs.
Rebuild the section from the already verified records and their typed
fields. Never follow a dead LSDA's relocations into another section. -/
namespace LinkReference.Dynamic.GcTables
open Relr.Elf LinkObjects Exceptions

def pad (pos : Nat) (r : Exceptions.Record) :=
  if r.types.isEmpty then 0 else (4 - (pos+r.payload.length)%4)%4

def next (pos : Nat) (r : Exceptions.Record) := pos + pad pos r + r.payload.length

def relocate (id : Nat) : Nat → List Exceptions.Record → List Exceptions.Record
  | _, [] => []
  | pos, r::rs =>
    {r with table := id, addend := pos+pad pos r} :: relocate id (next pos r) rs

def content : Nat → List Exceptions.Record → List Nat
  | _, [] => []
  | pos, r::rs => List.replicate (pad pos r) 0 ++ r.payload ++ content (next pos r) rs

def compact (parts : List Part) (rs : List Exceptions.Record) :
    Except String (Option Batch.Group × List Exceptions.Record) := do
  if rs.isEmpty then return (none,[])
  let some first := parts.head? | throw "missing live exception table"
  need (rs.all fun r => parts.any (·.block.id == r.table)) "discarded live exception table"
  let id := first.block.id
  let data := content 0 rs
  let a := parts.foldl (fun n p => max n p.alignment) 4
  let table : Piece := ⟨".gcc_except_table",⟨id,1,2,0,data.length,0,0,0⟩,a,data⟩
  let p := {first with size := data.length, alignment := a}
  return (some ⟨table,[⟨p,0⟩]⟩,relocate id 0 rs)

end LinkReference.Dynamic.GcTables
