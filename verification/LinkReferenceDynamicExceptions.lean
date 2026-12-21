import LinkReferenceDynamicExceptionInput

/-! Re-encode both PC-relative edges in a zPLR frame stream. Keep a
separate description of the targets and byte strings for the audit. -/
namespace LinkReference.Dynamic.Exceptions
open Relr.Elf LinkObjects.Unwind
open Relr.Dynamic.PltX86 (fits disp)

structure Placed where
  row : Row
  lsda : Nat
  payload : List Nat
  instructions : List Nat

structure Expected where
  language : Language
  cie : Nat
  slot : Nat
  records : List Placed

def place (x : Input) (base : Nat) (bases : LinkPlan.Layout) : Except String Expected := do
  let some slot := bases.find? (·.id == x.slot) | throw "unplaced personality reference"
  let records ← x.records.mapM fun r => do
    let some body := Frames.retain bases r.frame | throw "unplaced exception frame function"
    let some data := bases.find? (·.id == r.table) | throw "unplaced exception table"
    return Placed.mk ⟨body.span,base+r.off⟩ (data.address+r.addend) r.payload body.instructions
  return ⟨x.language,base+x.origin,slot.address,records⟩

private def pointer (target field : Nat) : Except String (List Nat) := do
  return Relr.serialize 4 false [← Frames.relative target field]

def attach (layout : Job → Layout) (x : Input) (j : Job) (placement : Map → LinkPlan.Layout) : Except String Job :=
  FrameIndex.attachWith layout j placement (x.size+4) (x.plain.length+x.records.length) fun base bases => do
    let plain := x.plain.filterMap (Frames.retain bases)
    let e ← place x base bases
    let cie := LinkObjects.Cfi.exceptionCie (← pointer e.slot (e.cie+19))
    let live ← e.records.mapM fun r => do
      let ptr ← pointer r.lsda (r.row.fde+17)
      return Frames.Live.mk r.row.span ([4] ++ ptr ++ r.instructions)
    return [⟨LinkObjects.Cfi.cie,plain⟩,⟨cie,live⟩]

/-- Follow the CIE indirection through the decoded dynamic relocation,
including its undefined function, provider and optional version. -/
def Personality (lang : Language) (slot : Nat) (o : Relr.Dynamic.Dso) :=
  lang.library ∈ o.dir.needed ∧ ∃ i ∈ List.range o.raw.length,
    o.raw[i]? = some ⟨lang.personality,0x12,0,0,0⟩ ∧
    o.vers.entries[i]? = some lang.version ∧
    o.symbols[i]?.isSome = true ∧
    o.rs.head? = o.symbols[i]?.map (fun s => ⟨slot,.absolute s 0⟩)

def physical (b : ByteArray) : List Row :=
  ((output b true true).toOption.map Tables.frames).getD []

def Installed (x : Expected) (b : ByteArray) (o : Relr.Dynamic.Dso) :=
  fits x.slot (x.cie+19) ∧ number b (x.cie+19) 4 = disp x.slot (x.cie+19) ∧
  Personality x.language x.slot o ∧
  ∀ r ∈ x.records,
    r.row ∈ physical b ∧ fits r.lsda (r.row.fde+17) ∧
    number b (r.row.fde+17) 4 = disp r.lsda (r.row.fde+17) ∧
    Relr.Store.read (bytes b) r.lsda r.payload.length = r.payload ∧
    Relr.Store.read (bytes b) (r.row.fde+21) r.instructions.length = r.instructions

instance (x : Expected) (b : ByteArray) (o : Relr.Dynamic.Dso) : Decidable (Installed x b o) := by
  unfold Installed Personality fits
  infer_instance

end LinkReference.Dynamic.Exceptions
