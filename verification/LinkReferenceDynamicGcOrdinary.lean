import LinkReferenceDynamicGcRuntime
import LinkReferenceDynamicTls
import LinkReferenceDynamicExtended

/-! Collection for ordinary shared objects and freestanding PIEs. Use
the regular linker's definition and version choices before tracing the
physical relocation rows. Keep the original file and symbol indices. -/
namespace LinkReference.Dynamic.GcOrdinary
open Relr.Elf Relr.Elf.Objects
open Relr.Dynamic.Gc (Graph mark)
open LinkObjects

/-- Leave language-specific roots, TLS and exception tables
to the runtime collector. Ordinary PIC code needs no startup stub. -/
def runtime (inputs : List (Bool × InputFile)) (extra : List InputFile) :
    Except String Bool := do
  let (os,ds) := inputs.partition fun (_,b) => number b.bytes 16 2 == 1
  let fs ← os.mapM fun (_,b) => readInfoAs 8 1 b.bytes
  return SharedLanguage.requested fs || (← SharedLanguage.fragments (os.map (·.2.bytes)) fs) ||
    fs.any (fun f =>
    Tls.isProvider f || TlsUse.isConsumer f) ||
    ((ds.map Prod.snd ++ extra).map InputFile.bytes).any (fun b =>
      TlsStartup.languageDependency b || TlsUse.hasTemplate b)

structure Input where
  files : List Batch.ObjectFile
  defs : List Objects.Symbol
  exports : List Export
  pie : Bool
  publish : Bool

def read (objects : List ByteArray) (version : Option Name) (script : VersionScript)
    (pie publish : Bool) : Except String Input := do
  let files ← objects.indexed.mapM fun (i,b) => Batch.read objects i b
  let files := Batch.selectGroups files
  let defs ← Batch.regularDefinitions (files.indexed.flatMap fun (i,f) =>
    ((Batch.globals f).filter (·.sect != 0)).map fun s => {s with sect := s.sect + LinkIndex.stride * i})
  let refs := (files.flatMap Batch.globals).filter (·.sect == 0)
  let defs ← Batch.applyVisibility defs refs version script
  return ⟨files,defs,← exportsOf defs version script,pie,publish⟩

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
  p.files.map (GcRuntime.keep [] (mark (graph p required)))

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

def select (flavor : Selection.Order) (pie : Bool) (run : List Pie.Demand → Except String Selection.Inputs) (bound : Nat) :
    Except String (Result flavor pie run) := do
  let mut required := []
  for _ in [:bound+1] do
    let ⟨selected,picked⟩ ← Extended.witness (run required)
    let ⟨more,ok⟩ ← Extended.witness (demands flavor pie selected)
    if h : more = required then return ⟨selected,required,picked,h ▸ ok⟩
    required := more
  throw "unstable ordinary roots"

def prepare (flavor : Selection.Order) (inputs : List (Bool × InputFile))
    (extra : List InputFile) (soname : Name) (version interp : Option Name) (now : Bool)
    (runpath : Option Name) (script : VersionScript) (binding : LocalBinding)
    (output : OutputOptions) (allowHost publish : Bool) :
    Except String (Selection.Inputs × Job) := do
  checkPath runpath
  let objects := (inputs.filter fun (_,b) => number b.bytes 16 2 == 1).map (·.2.bytes)
  let p ← read objects version script interp.isSome publish
  let pick := fun names => Selection.prepare flavor inputs extra version [] script
    (some ((retained p names).flatMap strong))
  let result ← select flavor interp.isSome pick inputs.length
  let fs := result.selected
  let kept := retained p result.required
  let live := kept.map GcData.names
  let boot : Batch.Startup := {allowHost, live := some live.flatten.eraseDups, liveByFile := some live}
  let x ← Batch.assemble soname version interp kept fs.direct fs.runtime boot script binding
  let j ← Pie.finish (Pie.select x.job publish result.required) (flavor == .lld)
  let j := {j with now,runpath,output}
  let j ← FrameIndex.attach plan j (kept.flatMap Batch.ObjectFile.frames) x.bases
  return (fs,j)

end LinkReference.Dynamic.GcOrdinary
