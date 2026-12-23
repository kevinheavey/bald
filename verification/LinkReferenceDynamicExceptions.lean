import LinkReferenceDynamicExceptionInput
import LinkReferenceDynamicSource
import LinkReferenceDynamicRttiImage

/-! Re-encode both PC-relative edges in a zPLR frame stream. Keep a
separate description of the targets and byte strings for the audit. -/
namespace LinkReference.Dynamic.Exceptions
open Relr.Elf LinkObjects.Unwind
open Relr.Dynamic.PltX86 (fits disp)

structure Expected where
  language : Language
  ordinal : Nat
  cie : Nat
  slot : Nat
  records : List Placed

def placeRecord (base : Nat) (bases : LinkPlan.Layout) (r : Record) :
    Except String Placed := do
  let some body := Frames.retain bases r.frame | throw "unplaced exception frame function"
  let some data := bases.find? (·.id == r.table) | throw "unplaced exception table"
  let lsda := data.address+r.addend
  let types ← r.types.mapM fun t => do
    let some ptr := bases.find? (·.id == t.slot.id) | throw "unplaced type reference"
    return TypeEntry.mk t.index (ptr.address+t.slot.offset) t.slot.target
  -- Compute the expected payload from the decoded handler indices,
  -- independently of the ordinary relocation writer used by the PIE.
  let patches ← types.mapM fun t => do
    let off := r.payload.length-4*t.index
    let value ← Frames.relative t.slot (lsda+off)
    return Relr.FileHistory.word 4 false off value
  let payload := patched r.payload patches
  return Placed.mk ⟨body.span,base+r.off⟩ lsda payload body.instructions types

def place (x : Input) (base : Nat) (bases : LinkPlan.Layout) (ordinal := 0) :
    Except String Expected := do
  let personality :: _ := x.slots | throw "missing personality reference"
  let some slot := bases.find? (·.id == personality.id) | throw "unplaced personality reference"
  let records ← x.records.mapM (placeRecord base bases)
  return ⟨x.language,ordinal,base+x.origin,slot.address,records⟩

end LinkReference.Dynamic.Exceptions
