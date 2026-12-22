import LinkReferenceDynamicExceptionInput
import LinkReferenceDynamicRttiImage

/-! Re-encode both PC-relative edges in a zPLR frame stream. Keep a
separate description of the targets and byte strings for the audit. -/
namespace LinkReference.Dynamic.Exceptions
open Relr.Elf LinkObjects.Unwind
open Relr.Dynamic.PltX86 (fits disp)

structure TypeEntry where
  index : Nat
  slot : Nat
  name : Name

structure Placed where
  row : Row
  lsda : Nat
  payload : List Nat
  instructions : List Nat
  types : List TypeEntry

def Placed.typeField (r : Placed) (t : TypeEntry) := r.lsda + (r.payload.length - 4*t.index)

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

private def pointer (target field : Nat) : Except String (List Nat) := do
  return Relr.serialize 4 false [← Frames.relative target field]

def attach (layout : Job → Layout) (xs : List Input) (j : Job) (placement : Map → LinkPlan.Layout) :
    Except String Job := do
  let some last := xs.getLast? | throw "missing exception groups"
  let count := (xs.map fun x => x.plain.length+x.records.length).sum
  FrameIndex.attachWith layout j placement (last.size+4) count fun base bases => do
    let plain := (xs.flatMap Input.plain).filterMap (Frames.retain bases)
    let groups ← xs.mapM fun x => do
      let e ← place x base bases
      let cie := LinkObjects.Cfi.exceptionCie (← pointer e.slot (e.cie+19))
      let live ← e.records.mapM fun r => do
        let ptr ← pointer r.lsda (r.row.fde+17)
        return Frames.Live.mk r.row.span ([4] ++ ptr ++ r.instructions)
      return Frames.Group.mk cie live
    return ⟨LinkObjects.Cfi.cie,plain⟩ :: groups

def physical (b : ByteArray) : List Row :=
  ((output b true true).toOption.map Tables.frames).getD []

/-- A non-null signed field points to a slot carrying either an
absolute relocation to external RTTI or a relative pointer to the
retained descriptor of a user-defined class. -/
def TypeEntry.Checked (t : TypeEntry) (r : Placed) (b : ByteArray) (o : Relr.Dynamic.Mixed.Image)
    (classes : List Rtti.Entry) (ps : Rtti.Pointers) :=
  let p := r.typeField t
  0 < t.index ∧ 4*t.index ≤ r.payload.length ∧
    fits t.slot p ∧ number b p 4 = disp t.slot p ∧ number b p 4 ≠ 0 ∧
    if Cxx.imported t.name then
      Cxx.stdlib ∈ o.dir.needed ∧ ∃ i ∈ List.range o.raw.length,
        i = (o.raw.map Relr.Dynamic.DynSym.name).idxOf t.name ∧
        o.raw[i]? = some ⟨t.name,0x11,0,0,0⟩ ∧
        o.ver.entries[i]? = some (some ⟨Cxx.typeVersion t.name,false,some Cxx.stdlib⟩) ∧
        ps.absolute t.slot i 0
    else
      ∃ d ∈ classes, d.name = t.name ∧ ps.relative t.slot d.address

def Encoded (x : Expected) (b : ByteArray) (personality : Prop)
    (typed : Placed → TypeEntry → Prop) :=
  fits x.slot (x.cie+19) ∧ number b (x.cie+19) 4 = disp x.slot (x.cie+19) ∧
  personality ∧
  ∀ r ∈ x.records,
    r.row ∈ physical b ∧ fits r.lsda (r.row.fde+17) ∧
    number b (r.row.fde+17) 4 = disp r.lsda (r.row.fde+17) ∧
    Relr.Store.read (bytes b) r.lsda r.payload.length = r.payload ∧
    Relr.Store.read (bytes b) (r.row.fde+21) r.instructions.length = r.instructions ∧
    (∀ t ∈ r.types, typed r t) ∧
    x.cie + number b (r.row.fde+4) 4 = r.row.fde+4 ∧ x.cie+32 ≤ r.row.fde ∧
    number b (x.cie+19) 4 ≠ 0 ∧ number b (r.row.fde+17) 4 ≠ 0

end LinkReference.Dynamic.Exceptions
