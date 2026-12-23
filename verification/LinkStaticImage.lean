import LinkPicFixed
import LinkReferenceRuntimeImage
import LinkPicRuntime
import LinkStaticFrames
import LinkStaticLower

/-! Fixed x86-64 executables built from a C library's own startup files.
They combine GOT slots, local-exec TLS, verbatim unwind records, ordinary
notes, linker-defined boundaries and an IRELATIVE table. The TLS template
has a load of its own before the packed ordinary sections. -/
namespace LinkReference.Static
open LinkObjects LinkPlan LinkResolve Relr.Elf
open Relr.Dynamic.TlsLayout.Mir (threadPointer)
open Relr.Mapping (loadedByte)

structure Placed where
  /-- Live parts with compacted unwind records and without the GOT. -/
  job : Job
  /-- The same parts and the GOT, in placement form. -/
  full : Job
  body : Nat
  noteOff : Nat
  tls : List Tls.Slot
  block : Option Relr.Dynamic.TlsLayout.Mir.Header
  loads : List Packing.Region
  file : Nat
  stop : Nat

namespace Placed

def outputs (x : Placed) := x.loads.flatMap Packing.Region.outputs
def slots (x : Placed) := (x.outputs.indexedFrom x.tls.length).flatMap members
/-- Every member of a section shares the start of its load. -/
def sectionBases (s : Packing.OutputSection) : Layout :=
  let file := s.region.file
  let addr := s.region.addr
  s.placed.pieces.map fun p =>
    ⟨p.part.block.id,p.addr,coordinate p.part (if p.part.zeroFill then s.diskEnd else file + (p.addr-addr))⟩

theorem sectionBases_eq (s : Packing.OutputSection) (n : Nat) :
    sectionBases s = (members (n,s)).map Slot.base := by
  simp only [sectionBases,members,List.map_map]
  rfl

def layout (x : Placed) : Layout :=
  x.tls.map Tls.Slot.base ++ x.outputs.flatMap sectionBases ++ x.job.absoluteBases

theorem layout_slots (x : Placed) :
    x.layout = x.tls.map Tls.Slot.base ++ x.slots.map Slot.base ++ x.job.absoluteBases := by
  have h := congrArg (List.flatMap sectionBases) (List.indexedFrom_map_snd x.tls.length x.outputs)
  rw [List.flatMap_map] at h
  simp only [layout,slots,List.map_flatMap,← h]
  simp only [fun p : Nat × Packing.OutputSection => sectionBases_eq p.2 p.1]

def address (x : Placed) (name : List Nat) : Option Nat :=
  (lookup x.job.source.input (key name)).map (target x.layout)

def tp (x : Placed) := (x.block.map threadPointer).getD 0
def template (x : Placed) := (x.block.map Relr.Dynamic.TlsLayout.Mir.Header.vaddr).getD 0

/-- The writable zero tail of the TLS template is not program BSS. Keep
its load out of the values of names such as __bss_start. -/
def ordinary (x : Placed) : List Program :=
  [Program.linear ⟨1,0,origin,x.body,x.body⟩ 4 page] ++ x.loads.map (fun r => r.program)

def programs (x : Placed) : List Program :=
  [Program.linear ⟨1,0,origin,x.body,x.body⟩ 4 page] ++ x.block.toList.flatMap Tls.programs ++
    x.loads.map (fun r => r.program) ++ [Program.linear ⟨0x6474e551,0,0,0,0⟩ 6 16] ++
    propertyPrograms x.job.propertyBytes x.noteOff ++ notePrograms x.outputs

end Placed

/-- An FDE lives with its code. Every other use needs its target. -/
def compacted (j : Job) : ResultOf Job := do
  let ids := Std.HashSet.ofList (j.parts.map (·.block.id) ++ j.absoluteIds)
  let index := winners j.source.input
  let live := fun (a : Site) => (a.key.bind index.find).any fun d => ids.contains d.sectionId
  let parts ← j.parts.mapM fun p => do
    if !p.block.unwind then return p
    let q ← StaticFrames.compact live p
    need (q.block.sites.all fun a => a.key.isNone || a.weakUndef || live a)
      "unwind record refers to a discarded section"
    return q
  return {j with parts}

def place (raw : Job) (relax : Bool) : ResultOf Placed := do
  let j ← compacted raw
  let full := Pic.withGot j relax
  let (frames,rest) := full.parts.partition (·.block.unwind)
  let (tls,normal) := rest.partition fun p => isTls p.flags
  let sections := (← StaticFrames.join frames).toList ++ Packing.ordinary normal
  need (Packing.validOrder ((Tls.arranged tls).map (·.block.id)) sections) "SHF_LINK_ORDER records cannot follow their owners"
  let groups := Packing.runs sections
  let headers := groups.length + 2 + (if tls.isEmpty then 0 else 2) + j.propertyCount +
    (sections.filter (·.first.note)).length
  let noteOff := 64 + 56*headers
  let body := up (noteOff + j.propertyBytes.length)
  let ts := Tls.template body tls
  let h := Tls.header ts
  let pos := (h.map fun t => up (t.vaddr+t.memsz)).getD (origin+body)
  let file := (h.map fun t => max body (up (t.offset+t.filesz))).getD body
  let x : Placed := ⟨j,full,body,noteOff,ts,h,Packing.allocate pos file groups,
    Packing.extent true pos file groups,Packing.extent false pos file groups⟩
  need (x.programs.length == headers && headers < 0xffff && x.stop < 2^47 &&
    x.programs.all fun p => decide p.SafeTail || p.segment.kind != 1) "static image headers or loads exceed bounds"
  need (h.isSome == !tls.isEmpty) "invalid TLS template"
  return x

def tables (x : Placed) : OutputTables :=
  let t := Runtime.tables x.full x.tls x.outputs x.slots x.template x.file
  {t with allocated := t.allocated ++ propertySections x.job.propertyBytes x.noteOff}

def plan (x : Placed) (relax : Bool) : ResultOf Pic.Plan := do
  let l := x.layout
  need (covered {x.job.source with blocks := x.job.parts.map Part.block} l) "invalid static placement"
  let t := tables x
  need t.encodable "static image tables exceed bounds"
  let ph := x.programs
  let hdr := elfHeader t.osabi (target l x.job.start) ph.length t.shoff t.count
  let cells := ph.indexed.flatMap fun (i,d) => programCells (64+i*56) d
  let dir : Directory := ⟨x.body,x.file,t.shoff,t.count,
    hdr ++ cells ++ literalCells x.noteOff x.job.propertyBytes,t.cells,Startup.padding x.slots⟩
  need (dir.size ≤ Relr.Mapping.limit) "static image too large"
  let index := winners x.job.source.input
  let lowered := {x.job with threadPointer := some x.tp, parts := x.job.parts.map fun p =>
    {p with block := {p.block with
      sites := p.block.sites.map (Pic.Combined.lowerTls index.find x.tp x.template p)}}}
  return ⟨dir,Pic.fields lowered l (atId l (Pic.freshId x.job)) relax,target l x.job.start⟩

/-! Linker-defined names, with the values that this layout gives them. -/

def bounds (x : Placed) (e : SectionBounds.Edge) : ResultOf SectionBounds.Binding := do
  let [h] := x.outputs.filter (·.row.name == e.secName)
    | throw "section bounds require one matching output section"
  need ((h.placed.pieces.map (·.part.block.id)).isPerm e.ids)
    "section bounds require all and only the named inputs"
  return ⟨e,e.atBase h h.row.addr⟩

def input (r : Request) : ResultOf Job := do
  need (r.options.definitions.all fun a => a.value < 2^64) "assignment outside ELF64"
  let j ← parseWith r.regular [] r.gc r.options .picRuntime
  need (j.parts.all fun p => !p.zeroFill || p.block.sites.isEmpty) "relocation in a zero-filled section"
  Runtime.checkTypes r.regular j.source.input
  need (j.parts.any fun p => p.block.id == j.start.sectionId && partPermissions p == 5 &&
    !p.zeroFill && j.start.value < p.size) "invalid executable entry"
  need (j.parts.all fun p => max 1 p.alignment ∣ maxAlignment &&
    (partPermissions p == 4 || partPermissions p == 5 || partPermissions p == 6))
    "unsupported section permissions or alignment"
  return j

/-- Names without a provider take their values from a first placement.
The second one must select the same files and give the same values. -/
def resolve (r : Request) (relax : Bool) : ResultOf Placed := do
  need (r.archives.isEmpty && r.options.script.isNone) "static images require selected inputs"
  let (i,ps,_) ← decodeWith r.regular [] r.options .picRuntime
  let dyn := WeakDynamic.missing r.options i
  let xs := Boundaries.missing r i ps
  let g := Pic.Fixed.ranges r i ps
  if !dyn && xs.isEmpty && g.enabled.isEmpty && g.omitted.isEmpty then return ← place (← input r) relax
  let base := WeakDynamic.supply r dyn
  let first := SectionBounds.supply base g.omitted (g.enabled.map SectionBounds.trial)
  let trial ← place (← input (Boundaries.supply first xs [])) relax
  need (xs.all (Boundaries.defined trial.ordinary)) "ELF header is not mapped"
  let groups ← g.enabled.mapM (bounds trial)
  let final ← input (Boundaries.supply (SectionBounds.supply base g.omitted groups) xs trial.ordinary)
  let hide := fun (a : Assignment) => g.omitted.any (fun e => e.name.bytes == a.name.bytes) ||
    WeakDynamic.omitted dyn a
  let final := {final with options := {final.options with
    definitions := final.options.definitions.filter fun a => !hide a}}
  let x ← place final relax
  need (xs.all fun s => Boundaries.value trial.ordinary s.kind == Boundaries.value x.ordinary s.kind)
    "unstable linker-defined symbol"
  let again ← g.enabled.mapM (bounds x)
  need (decide (again.map SectionBounds.Binding.target = groups.map SectionBounds.Binding.target))
    "unstable section bounds"
  return x

/-! Read the unwind table and the IRELATIVE table back from the image. -/

/-- The range of the joined unwind section is a whole number of records,
and only the last can be the zero word that ends the table. -/
def framed (x : Placed) (b : ByteArray) : Bool :=
  (x.outputs.filter (·.placed.group.first.block.unwind)).all fun s =>
    (Cfi.entries b s.file (s.placed.stop-s.placed.addr)).isSome

/-- The final addresses of one function and of its resolver. -/
structure Target where
  stub : Nat
  resolver : Nat

structure Table where
  plt : Nat
  slots : Nat
  records : Nat
  targets : List Target

/-- The k-th function address is a stub whose jump reads the k-th slot.
The k-th record asks for the k-th resolver to fill that slot. -/
def Table.Entry (t : Table) (b : ByteArray) (k : Nat) (s : Target) : Prop :=
  let ps := segments b
  let slot := t.slots+8*k
  let row := t.records+24*k
  s.stub = t.plt+16*k ∧
  (∀ n < 6, loadedByte ps (bytes b) (s.stub+n) = StaticIfunc.code[n]?) ∧
  (word b 4 ps (s.stub+6)).map (fun d => (s.stub+10+d) % 2^32) = some (slot % 2^32) ∧
  word b 8 ps row = some slot ∧ word b 8 ps (row+8) = some StaticIfunc.irelative ∧
  word b 8 ps (row+16) = some s.resolver

instance (t : Table) (b : ByteArray) (k : Nat) (s : Target) : Decidable (t.Entry b k s) := by
  unfold Table.Entry
  infer_instance

def Table.Holds (t : Table) (b : ByteArray) : Prop :=
  ∀ row ∈ t.targets.zipIdx, t.Entry b row.2 row.1

instance (t : Table) (b : ByteArray) : Decidable (t.Holds b) := by
  unfold Table.Holds
  infer_instance

def targets (address : List Nat → Option Nat) (stubs : List StaticIfunc.Stub) : Option (List Target) :=
  stubs.mapM fun s => do return ⟨← address s.name,← address s.target⟩

/-- One table of bindings and bases serves every stub. Without `macro_inline`
Lean compiles a function that returns a function with all their arguments, and
would build the tables again for each name. -/
@[macro_inline] def indexedAddress (x : Placed) : List Nat → Option Nat :=
  let index := winners x.job.source.input
  let bases := AddressIndex.build x.layout
  fun name => (index.find (key name)).map fun d =>
    (AddressIndex.atBase bases d.sectionId).address + d.value

theorem address_indexed (x : Placed) : indexedAddress x = x.address := by
  funext name
  simp only [indexedAddress,Placed.address,winners,AddressIndex.atBase_build]
  rfl

/-- The generated object is the last input. GC can remove its table only
together with the bounds that a C library's startup code reads. -/
def table (x : Placed) (files : Nat) (stubs : List StaticIfunc.Stub) : Option Table := do
  let id := fun n => n + LinkIndex.stride * (files-1)
  let layout := x.layout
  let at' := fun n => (layout.find? fun b => b.id == id n).map (·.address)
  return ⟨← at' 1,← at' 2,← at' 3,← targets (indexedAddress x) stubs⟩

structure Image where
  plan : Pic.Plan
  placed : Placed
  table : Option Table

def Image.Verified (x : Image) (b : ByteArray) : Prop :=
  framed x.placed b = true ∧ ∀ t ∈ x.table, t.Holds b

instance (x : Image) (b : ByteArray) : Decidable (x.Verified b) := by
  unfold Image.Verified
  infer_instance

structure Input where
  request : Request
  stubs : List StaticIfunc.Stub
  relax : Bool

def build (s : Input) (relax : Bool) : ResultOf Image := do
  let x ← resolve s.request relax
  let t := if s.stubs.isEmpty then none else table x s.request.regular.length s.stubs
  need (s.request.gc || s.stubs.isEmpty || t.isSome) "missing IRELATIVE table"
  return ⟨← plan x relax,x,t⟩

def prepare (s : Input) : ResultOf Image := do
  let x ← build s s.relax
  -- A far target may be out of direct reach even with the GOT nearby.
  if s.relax && !x.plan.fields.all (fun f => f.fits x.plan.dir.size) then return ← build s false
  return x

def link (s : Input) : ResultOf ByteArray := do
  let x ← prepare s
  let some b := x.plan.write | throw "unrepresentable static layout or relocation"
  need (decide (x.Verified b)) "invalid static unwind or IRELATIVE table"
  return b

def check (s : Input) (b : ByteArray) : Bool :=
  match prepare s with
  | .error _ => false
  | .ok x => x.plan.check b && decide (x.Verified b)

end LinkReference.Static
