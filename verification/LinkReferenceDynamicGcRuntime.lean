import LinkReferenceDynamicGcData
import LinkReferenceDynamicSharedLanguage

/-! Collection after COMDAT selection and before packing. The source of
an exception edge is its function. Neither an ordinary FDE nor another
LSDA in the same section can keep an otherwise dead function alive. -/
namespace LinkReference.Dynamic.GcRuntime
open Relr.Elf Relr.Elf.Objects
open LinkObjects
open Relr.Dynamic.Gc (Graph mark)

def requested (inputs : List (Bool × InputFile)) : Except String Bool := do
  for (_,f) in inputs do
    let b := f.bytes
    if number b 16 2 != 1 then continue
    let f ← readInfoAs 8 1 b
    if f.sections.any (fun s => s.size > 0 && s.flags &&& 2 != 0 &&
        (s.flags &&& 0x404 != 0 || LinkArrays.isArray s.kind)) then return true
  return false

def definitions (p : Libc.Program) :=
  Batch.regularDefinitions (p.files.indexed.flatMap fun (i,f) =>
    ((Batch.globals f).filter (·.sect != 0)).map fun s => {s with sect := s.sect + LinkIndex.stride * i})

def destination (index : Batch.Index) (i : Nat) (s : Objects.Symbol) : Option Nat :=
  if s.binding == 0 then
    if s.sect == 0 then none else some (s.sect + LinkIndex.stride * i)
  else (index.rows s.name).head?.map (·.sect)

def exceptionEdges (e : Exceptions.Input) :=
  e.records.flatMap fun r =>
    (r.table :: (e.slots.map (·.id) ++ r.types.map (·.slot.id))).map (r.frame.code,·)

/-- Clang can place all local catch type pointers in a single section.
Recognize only complete arrays of private, checked slots with no other
symbols or regular references to the section. Ordinary data retains
the ELF section as the unit of reachability. -/
def owners (es : List Exceptions.Input) (f : Batch.ObjectFile) (p : Part) :
    List (Nat × List Nat) := Id.run do
  let id := p.block.id
  let some s := f.info.sections[id%LinkIndex.stride]? | return []
  if s.kind != 1 || s.flags != 3 || f.info.symbols.any (fun sym =>
      sym.sect == s.index && sym.info != 3) then return []
  let rows := rowOffsets f.info s
  if rows.length*8 != s.size then return []
  let rs := es.flatMap Exceptions.Input.records
  let fields := rows.map fun row =>
    let users := rs.filter fun r => r.types.any fun t => t.slot.reference.isEmpty &&
      t.slot.id == id && t.slot.offset == number f.data row 8
    (row,users.map (·.frame.code))
  if fields.any (·.2.isEmpty) then return []
  for part in f.parts do
    if isExceptionTable part.name then continue
    let some sec := f.info.sections[part.block.id%LinkIndex.stride]? | return []
    for row in rowOffsets f.info sec do
      if f.info.symbols[number f.data (row+12) 4]?.any (·.sect == s.index) then return []
  return fields

def sources (cells : List (Nat × List Nat)) (id row : Nat) :=
  (cells.lookup row).getD [id]

def ordinary (p : Libc.Program) (pie exports : Bool) (required : List Name) : Except String Graph := do
  let defs ← definitions p
  let index := Batch.Index.lookup defs
  let mut roots := (defs.filter fun s =>
    (pie && s.name == ascii "main") || (Batch.visible s && (exports || required.contains s.name))).map (·.sect)
  let mut edges := []
  for (i,f) in p.files.indexed do
    for part in f.parts do
      let id := part.block.id
      let some sec := f.info.sections[id%LinkIndex.stride]? | throw "missing collection input"
      if startup part.name sec.flags || LinkArrays.isArray sec.kind || sec.flags &&& 0x200000 != 0 then
        roots := id :: roots
      if sec.flags &&& 0x80 != 0 then
        edges := (sec.link + LinkIndex.stride * i,id) :: edges
      if isExceptionTable part.name then continue
      let cells := owners p.exceptions f part
      for row in rowOffsets f.info sec do
        let some s := f.info.symbols[number f.data (row+12) 4]? | throw "bad collection symbol"
        if let some target := destination index i s then
          edges := (sources cells id row).map (·,target) ++ edges
  return ⟨roots,edges⟩

def graph (p : Libc.Program) (pie exports : Bool) (required : List Name) : Except String Graph := do
  let g ← ordinary p pie exports required
  return {g with edges := g.edges ++ p.exceptions.flatMap exceptionEdges}

def keep (es : List Exceptions.Input) (marked : List Nat) (f : Batch.ObjectFile) : Batch.ObjectFile :=
  let (ps,drop) := f.parts.partition fun p =>
    marked.contains p.block.id && !isExceptionTable p.name
  {f with
    omitted := (ps.flatMap (owners es f)).filterMap fun (row,users) =>
      if users.any marked.contains then none else some row
    parts := ps, frames := f.frames.filter (fun r => marked.contains r.code),
    discarded := f.discarded ++ drop.map (fun p => p.block.id%LinkIndex.stride)}

def active (marked : List Nat) (es : List Exceptions.Input) :=
  (es.flatMap Exceptions.Input.records).filter fun r => marked.contains r.frame.code

def collect (p : Libc.Program) (g : Graph) : Except String Libc.Program := do
  let marked := mark g
  let files := p.files.map (keep p.exceptions marked)
  let tables := (p.files.flatMap Batch.ObjectFile.parts).filter fun t =>
    isExceptionTable t.name && marked.contains t.block.id
  let (table,rs) ← GcTables.compact tables (active marked p.exceptions)
  let slots := p.exceptions.flatMap Exceptions.Input.slots
  let es ← Exceptions.groupInputs slots (files.flatMap Batch.ObjectFile.frames) rs
  let classes := p.classes.filter fun d => marked.contains d.id
  let live := (files.flatMap GcData.names).eraseDups
  let boot := {p.startup with live := some live, handle := live.contains Batch.Handle.name}
  let helpers := if es.any (·.language == .staticRust) then GcHelpers.omitted p.files marked else []
  return ⟨files,es,classes,boot,table,helpers⟩

/-- A direct DSO can require an executable definition even when none
of the regular inputs references it. Discarded as-needed files supply
no roots. LLD uses the live undefined names when retaining libraries. -/
def demands (files : Selection.Inputs) : Except String (List Name) := do
  let ds ← (files.direct ++ files.runtime).mapM fun lib => Relr.Dynamic.Mixed.image lib.source
  let mut live := (ds.take files.direct.length).map (·.dir.soname)
  for _ in [:ds.length] do
    let more := (ds.filter (fun d => live.contains d.dir.soname)).flatMap (·.dir.needed)
    if more.all live.contains then break
    live := (live ++ more).eraseDups
  let active := ds.filter (fun d => live.contains d.dir.soname)
  return ((active.flatMap (·.raw)).filter
    (fun s => s.shndx == 0 && s.info/16 != 0)).map (·.name) |>.eraseDups

def keys (p : Libc.Program) : Except String (List Selection.Key) :=
  (p.startup.live.getD []).mapM fun raw => do
    let (n,v) ← spelling raw
    return (n,v.map (·.name))

def prepare (flavor : Selection.Order) (inputs : List (Bool × InputFile))
    (runtime : List InputFile) (abi : List Import) (pie exports : Bool)
    (rust : Option ByteArray) : Except String (Selection.Inputs × Libc.Program) := do
  let objects := (inputs.filter fun (_,b) => number b.bytes 16 2 == 1).map (·.2.bytes)
  let p ← Libc.program objects (← rust.mapM RustStd.read)
  let initial ← collect p (← graph p pie exports [])
  let mut current := initial
  let mut required := []
  for _ in [:inputs.length+1] do
    let files ← Selection.prepare flavor inputs runtime none abi {} (some (← keys current))
    let more ← demands files
    if more == required then return (files,current)
    required := more
    current ← collect p (← graph p pie exports required)
  throw "unstable application roots"

end LinkReference.Dynamic.GcRuntime
