import LinkReferenceDynamicGcRuntime
import LinkReferenceDynamic
import DynTlsElf
import LinkReferenceDynamicExtended

/-! Collection for ordinary shared objects and freestanding PIEs. Use
the regular linker's definition and version choices before tracing the
physical relocation rows. Keep the original file and symbol indices. -/
namespace LinkReference.Dynamic.GcOrdinary
open Relr.Elf Relr.Elf.Objects
open Relr.Dynamic.Gc (Graph mark)
open LinkObjects

structure Input where
  files : List Batch.ObjectFile
  defs : List Objects.Symbol
  exports : List Export
  pie : Bool
  publish : Bool

def root (p : Input) (required : List Pie.Demand) (e : Export) :=
  (p.pie && e.name == ascii "_start") ||
  (Batch.visible e.toSymbol && (!p.pie || p.publish || Pie.requested required e))

def pinned (f : Batch.ObjectFile) (p : Part) :=
  f.info.sections[p.block.id%LinkIndex.stride]?.any fun s =>
    startup p.name s.flags || LinkArrays.isArray s.kind || s.flags &&& 0x200000 != 0

def target (es : List Export) (index : Batch.Index) (file : Nat)
    (s : Objects.Symbol) : Option Nat := do
  if s.binding == 0 || s.sect != 0 then return ← GcRuntime.destination index file s
  let (name,v) ← (spelling s.name).toOption
  let e ← es.find? fun e =>
    (Selection.keys e.name (e.version.map (·.name)) e.nondefault).contains (name,v.map (·.name))
  return e.sect

def rows (f : Batch.ObjectFile) (p : Part) :=
  (f.info.sections[p.block.id%LinkIndex.stride]?).toList.flatMap f.rows

def links (f : Batch.ObjectFile) (p : Part) :=
  (f.info.sections[p.block.id%LinkIndex.stride]?).toList.filterMap fun s =>
    if s.flags &&& 0x80 != 0 then some (s.link + LinkIndex.stride * (p.block.id/LinkIndex.stride),p.block.id) else none

def groupEdges (f : Batch.ObjectFile) (p : Part) :=
  (f.owner.sectionGroups.filter (·.sections.contains p.block.id)).flatMap fun g =>
    g.sections.map fun id => (p.block.id,id)

def edges (es : List Export) (index : Batch.Index) (f : Batch.ObjectFile) (p : Part) :=
  links f p ++ groupEdges f p ++ (rows f p).filterMap fun row => do
    let s ← f.info.symbols[number f.data (row+12) 4]?
    return (p.block.id,← target es index (p.block.id/LinkIndex.stride) s)

def graph (p : Input) (required : List Pie.Demand) : Graph :=
  let defs := (p.exports.filter (root p required)).map (·.sect)
  let pins := p.files.flatMap fun f => (f.parts.filter (pinned f)).map (·.block.id)
  let index := Batch.Index.lookup p.defs
  ⟨defs ++ pins,p.files.flatMap fun f => f.parts.flatMap (edges p.exports index f)⟩

def retained (p : Input) (required : List Pie.Demand) :=
  let marked := mark (graph p required)
  p.files.map fun f => GcRuntime.keep [] marked (Batch.Common.sweep marked f)

def strong (f : Batch.ObjectFile) :=
  let live := GcData.names f
  (Batch.globals f).filterMap fun s => do
    guard (s.sect == 0 && Batch.strong s && live.contains s.name)
    let (name,v) ← (spelling s.name).toOption
    return (name,v.map (·.name))

def demands (flavor : Selection.Order) (pie : Bool) (fs : Selection.Inputs) :=
  if pie then Pie.demands fs.direct fs.runtime (fs.scope flavor) else .ok []

/-- Retained dependencies can introduce new roots in the executable,
which in turn can add live imports. Accept only a stable selection. -/
structure Result (flavor : Selection.Order) (pie : Bool) (run : List Pie.Demand → Except String Selection.Inputs) where
  selected : Selection.Inputs
  required : List Pie.Demand
  picked : run required = .ok selected
  stable : demands flavor pie selected = .ok required

end LinkReference.Dynamic.GcOrdinary
