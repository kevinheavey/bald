import PeLinkPrepare
import PeLinkLive
import PeLinkReloc
import PeLinkImage
import PeLinkTablesRelocations
import PeLinkTablesExports
import CoreLinkLayout

/-! Where each input section goes, and what its relocated fields hold. The
writer follows a `Plan`, and the audit compares the finished file with it. -/
namespace PeLink.Link
open CoreLink CoreLink.Layout
open Std

/-- An input section in the image. Addresses are relative to the image base. -/
structure Part where
  piece : Piece
  section_ : Section
  address : Nat
  /-- The position of its output section in `Plan.names`. -/
  group : Nat
  deriving Inhabited

def Part.stop (p : Part) : Nat := p.address+p.section_.size

/-- A section of the image. -/
structure Output where
  name : String
  /-- IMAGE_SCN_*. -/
  flags : Nat
  address : Nat
  size : Nat
  /-- The size up to the last byte that is not known to be zero. -/
  filled : Nat
  deriving Repr, Inhabited

structure Plan where
  job : Job
  resolved : Resolved
  records : Array Record
  headerSize : Nat
  /-- In order of address. -/
  outputs : Array Output
  /-- The names of all output sections, with those that stay empty. -/
  names : Array String
  /-- In order of address, too. -/
  parts : Array Part
  /-- The address of each part. -/
  index : HashMap Piece Nat
  /-- The address of the entry point, which a DLL can lack. -/
  entry : Option Nat
  /-- Fields that the loader rebases, with IMAGE_REL_BASED_*, in order. -/
  rebased : List (Nat × Nat)
  /-- Address and size of the table of base relocations. -/
  relocations : Nat × Nat
  /-- Address and size of the export directory. -/
  exports : Nat × Nat := (0,0)
  /-- The start and the end of what each thread gets a copy of. -/
  template : Option (Nat × Nat) := none
  deriving Inhabited

/-! ## Names of output sections -/

/-- Sections that GCC and LLVM split by function, priority or hotness. -/
def families : List String :=
  [".text",".data",".rdata",".bss",".xdata",".pdata",".ctors",".dtors",".tls",".CRT"]

/-- The text after `$` only orders sections. MinGW compilers also put more
text after another dot. GNU ld takes a `.tls.NAME` for a section of its own. -/
def ownName (j : Job) (name : String) : String :=
  let first := (name.splitOn "$").headD name
  if j.style == .gnu then (families.find? fun f => first.startsWith (f ++ ".") && !(j.bfd && f == ".tls")).getD first else first

/-- Where a section goes that is merged into another, which can itself be merged. The first rule for a name counts. -/
def mergedName (rules : List (String × String)) : Nat → String → String
  | 0, name => name
  | fuel+1, name => match rules.lookup name with
    | some to => if to == name then name else mergedName rules fuel to
    | none => name

/-- The name after `/merge`. -/
def outputName (j : Job) (name : String) : String := mergedName j.merges.toList j.merges.size (ownName j name)

/-- Whether an input section holds exception rows. They keep their meaning in
whatever section `/merge` puts them, and nothing else gets it there. -/
def isRows (j : Job) (name : String) : Bool := ownName j name == ".pdata"

private def executes (flags : Nat) : Bool := flags &&& 0x20000000 != 0
private def writes (flags : Nat) : Bool := flags &&& 0x80000000 != 0

/-- Code, constants, data, storage without contents, then debug information. -/
private def rank (name : String) (ss : List Section) : Nat :=
  if name == headers then 0
  else if ss.any (·.discardable) then 5
  else if ss.any fun s => executes s.flags then 1
  else if ss.all (·.data.isEmpty) then 4
  else if ss.any fun s => writes s.flags then 3 else 2

/-- Whether an empty one is among call frame records, which tells the unwinder
to stop there. `p` is the position of a record. -/
def endsFrames (d : ByteArray) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, p =>
    match CoreLink.field d p 4 with
    | .ok 0 => true
    | .ok n => endsFrames d fuel (p+4+n)
    | .error _ => false

/-- The name that decides the order within an output section. MinGW compilers
name the section of a COMDAT group after its function or variable, which says nothing
about the order. In `.tls` and `.CRT` it still has to come after the start of the table. The end of all call frame information, from `crtend.o`, goes last.
GNU ld's script has `.tls$AAA` with `.tls` (`sortKey` puts it first). -/
def orderName (j : Job) (s : Section) : String :=
  if j.style == .microsoft then s.name
  else if j.bfd && s.name == ".tls$AAA" then ".tls"
  else if s.name == ".eh_frame" && endsFrames s.data s.data.size 0 then ".eh_frame~"
  else match s.name.splitOn "$" with
    | first::_::_ => if s.flags &&& 0x1000 != 0 && (".eh_frame"::families).contains first && ![".tls",".CRT"].contains first then first else s.name
    | _ => s.name

/-- The order within an output section. Import tables work because each DLL's
pieces are neighbors, in the same order in each table. -/
private def sortKey (j : Job) (files : Array Loaded) (p : Piece) (s : Section) : String × String :=
  (orderName j s,if s.name.startsWith ".idata" || s.name.startsWith ".didat" then
    match files[p.1]! with
    | .object o => o.path
    | .import i => i.path
  else if j.bfd && s.name == ".tls" then " " else "")

private def before (a b : String × String) : Bool := decide (a.1 < b.1) || a.1 == b.1 && decide (a.2 ≤ b.2)

private abbrev Item := (String × String) × Piece × Section

abbrev Group := String × List (Piece × Section)

/-- Collect sections by output section, in the order of the image. -/
def group (j : Job) (files : Array Loaded) (live : List (Piece × Section)) : List Group :=
  let named : List (String × Item) := live.map fun x => (outputName j x.2.name,sortKey j files x.1 x.2,x)
  let map : HashMap String (List Item) := named.foldr (fun (out,x) map => map.insert out (x :: map.getD out [])) {}
  let groups : List (Nat × Group) := map.toList.map fun (out,xs) =>
    (rank out (xs.map fun x => x.2.2),out,(xs.mergeSort fun a b => before a.1 b.1).map fun x => x.2)
  (groups.mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && decide (a.2.1 ≤ b.2.1)).map fun g => g.2

/-- Exception rows have to follow each other without gaps. GNU as leaves
out the alignment that BFD takes for granted, which is 4 on i386. -/
def alignOf (j : Job) (s : Section) : Nat :=
  if isRows j s.name then 4 else s.align.getD (if j.target == .i386 && j.style == .gnu then 4 else 16)

/-- Give the parts of one output section their places. Sections that are empty
take part, since symbols can be in them, but an output section is not made
for them alone. -/
def placeGroup (j : Job) (low number : Nat) (g : Group) : List Part × Option Output :=
  let empty := g.2.all fun x => x.2.size == 0
  let start := if empty then low else up j.sectionAlign low
  let spans := place start (g.2.map fun x => (x.2.size,alignOf j x.2))
  let parts := (g.2.zip spans).map fun ((p,s),a) => ({ piece := p, section_ := s, address := a.1, group := number } : Part)
  if empty then (parts,none) else
    let flags := g.2.foldl (fun f x => f ||| x.2.flags &&& 0xe0000060) 0
    let filled := parts.foldl (fun n p => if p.section_.data.isEmpty then n else p.address+p.section_.data.size-start) 0
    (parts,some { name := g.1, address := start, size := stop start spans-start, filled
                  flags := (if filled == 0 then 0x80 else 0) ||| flags ||| if g.2.any (·.2.discardable) then 0x2000000 else 0 })

def placeGroups (j : Job) (x : Plan) (gs : List Group) : Plan := gs.foldl (init := x) fun x g =>
  let low := max ((x.outputs.back?.map fun o => o.address+o.size).getD 0) ((x.parts.back?.map Part.stop).getD 0)
  let (parts,out) := placeGroup j (max x.headerSize low) x.names.size g
  { x with parts := x.parts ++ parts, outputs := x.outputs ++ out.toList, names := x.names.push g.1
           index := parts.foldl (fun m p => m.insert p.piece p.address) x.index }

/-! ## Relocations -/

namespace Plan
variable (x : Plan)

/-- The number, counted from one, and address of the section that holds an address. -/
def around (address : Nat) : Option (Nat × Nat) :=
  let inside := x.outputs.findIdx? fun o => o.address ≤ address && address < o.address+o.size
  -- An empty part can be at the end of a section.
  (inside <|> x.outputs.findIdx? fun o => address == o.address+o.size).map fun i => (i+1,x.outputs[i]!.address)

/-- What a definition stands for. None for a place in a section that the image leaves out. -/
def locate (d : Nat × Nat) : Result (Option Reloc.Target) :=
  match x.resolved.files[d.1]? with
  | some (.object o) =>
    match o.symbols[d.2]? with
    | none => .error "reference to a missing symbol"
    | some s =>
      match s.location with
      | .absolute => .ok (some { rva := (s.value : Int)-x.job.base, absolute := true })
      | .inside n =>
        match x.index[(d.1,n)]? with
        | none => .ok none
        | some a =>
          let place := x.around a
          -- Code adds the offset of a thread-local variable to the copy, also if the template is part of another section.
          let start := (x.template.filter fun t => t.1 ≤ a && a ≤ t.2).map (·.1) <|> place.map (·.2)
          .ok (some { rva := (a+s.value : Nat), origin := start.map (Int.ofNat ·), number := place.map (·.1) })
      | _ => .error s!"undefined symbol {s.name}"
  | _ => .error "reference to an import record"

/-- What a relocation of a part refers to. A weak name that nothing defines
is at address zero. -/
def target (p : Part) (q : Fixup) : Result (Option Reloc.Target) :=
  match x.resolved.definition p.piece.1 q.target with
  | none => .ok (some { rva := -(x.job.base : Int), absolute := true })
  | some d => x.locate d

/-- A relocated field: its position in the part, width, new contents and base relocation. -/
structure Field where
  offset : Nat
  width : Nat
  value : Nat
  rebase : Option Nat
  deriving DecidableEq, Repr, Inhabited

def dialect : Reloc.Dialect := if x.job.style == .gnu then .gnu else .microsoft

/-- How the loader has to change a field. Debug information is not loaded. -/
def _root_.PeLink.Link.Part.rebase (p : Part) (r : Reloc.Rule) (t : Reloc.Target) : Result (Option Nat) :=
  if p.section_.discardable then .ok none else r.rebase t

/-- Whether a field is the distance of a direct call or jump to a weak name that nothing defines. GCC writes one for
`if (f) f();`. It never runs. -/
def idle (p : Part) (q : Fixup) : Bool := p.section_.calls q.offset && x.resolved.absent p.piece.1 q.target

/-- The rule of a relocation. Address zero is out of reach on x64, so the distance of a call that never runs is cut to 32 bits. -/
def rule (p : Part) (q : Fixup) (r : Reloc.Rule) : Reloc.Rule :=
  if r = ⟨.relative 4,.bytes 4 .signed⟩ ∧ x.idle p q = true then ⟨.relative 4,.bytes 4 .wrap⟩ else r

/-- The effect of one relocation, if it has any. Debug information about code
that was left out keeps its field. -/
def resolve (p : Part) (q : Fixup) : Result (Option Field) :=
  match Reloc.entry x.dialect x.job.target q.kind with
  | .none => .ok none
  | .refused reason => .error s!"relocation type {q.kind}: {reason}"
  | .rule r => do
    match ← x.target p q with
    | none => if p.section_.discardable then return none else throw "reference to a section that was left out"
    | some t =>
      let old ← CoreLink.field p.section_.data q.offset r.field.width
      let value ← (x.rule p q r).apply ⟨x.job.base,p.address+q.offset⟩ t q.addend old
      return some ⟨q.offset,r.field.width,value,← p.rebase r t⟩

/-- Names for messages. -/
def describe (p : Part) (q : Option Fixup) : String :=
  match x.resolved.files[p.piece.1]? with
  | some (.object o) => s!"{o.path}: {p.section_.name}" ++
    (q.map fun q => s!"+{q.offset}: {((o.symbols[q.target]?).map (·.name)).getD "?"}").getD ""
  | _ => p.section_.name

def fields (p : Part) : Result (List Field) := do
  return (← p.section_.fixups.toList.mapM fun q => label (x.describe p (some q)) (x.resolve p q)).filterMap id

/-- What memory holds at a part. -/
def contents (p : Part) : Result ByteArray := do
  Patch.puts p.section_.data ((← x.fields p).map fun f => (f.offset,le f.width f.value))

/-- The base relocations that the fields of all parts need. -/
def rebases : Result (List (Nat × Nat)) := do
  let all ← x.parts.toList.mapM fun p => do
    if p.section_.discardable then return []
    return (← x.fields p).filterMap fun f => f.rebase.map (p.address+f.offset,·)
  return all.flatten.mergeSort fun a b => decide (a.1 ≤ b.1)

/-- A field that the runtime corrects, since a DLL has the data that it refers to. -/
structure Correction where
  /-- The address of the import slot, for which the link has filled in the field. -/
  slot : Nat
  /-- The address of the field. -/
  field : Nat
  width : Nat
  deriving DecidableEq, Repr, Inhabited

def correction (p : Part) (q : Fixup) : Result (Option Correction) :=
  if x.resolved.isAutomatic p.piece.1 q.target then
    match correctable x.job.target q.kind with
    | none => if q.kind == 0 then .ok none else .error "this use of a DLL's data needs `dllimport`"
    | some w => do
      let some t ← x.target p q | throw "no import slot"
      require (t.absolute = false ∧ 0 ≤ t.rva) "the import slot is not in the image"
      return some ⟨t.rva.toNat,p.address+q.offset,w⟩
  else .ok none

/-- Every use of data that is imported automatically. Debug information is not corrected. -/
def corrections : Result (List Correction) := do
  let all ← x.parts.toList.mapM fun p => do
    if p.section_.discardable then return []
    return (← p.section_.fixups.toList.mapM fun q => label (x.describe p (some q)) (x.correction p q)).filterMap id
  return all.flatten.mergeSort fun a b => decide (a.field ≤ b.field)

/-- The address of a name that is in the image. -/
def named (name : String) : Option Nat := do
  let (f,n,p) ← spot x.resolved name
  return (← x.index[(f,n)]?)+p

/-- Where the image starts, if it has an entry point. -/
def start : Option String → Result (Option Nat)
  | none => .ok none
  | some name => match x.named name with
    | some a => .ok (some a)
    | none => .error s!"entry point {name} is not in the image"

/-! ## Exports -/

private def _root_.PeLink.Link.Job.fileName (j : Job) : String := ((System.FilePath.mk j.output).fileName).getD j.output

/-- What programs that are linked with the import library ask for. -/
def _root_.PeLink.Link.Job.name (j : Job) : String := CoreLink.named (j.module.getD j.fileName)

/-- What the image calls itself. LLD only looks at the file's name. -/
def _root_.PeLink.Link.Job.title (j : Job) : String := if j.bfd then j.name else CoreLink.named j.fileName

/-- What an export leads to. -/
def aim (e : Offered) : Result ExportTarget :=
  match e.forward with
  | some s => .ok (.forward s)
  | none => match x.named e.symbol with
    | some a => .ok (.address a)
    | none => .error s!"cannot export {e.symbol}, which is not in a section of the image"

/-- One export with its address. -/
def offer (e : Offered) : Result Export := do
  let target ← x.aim e
  return { ordinal := e.ordinal.getD 0, names := if e.nameless then [] else [e.name], target }

def offers : Result (List Export) := x.job.exports.toList.mapM x.offer

/-! ## Exception rows and directories -/

def isUnwind (p : Part) : Bool := isRows x.job p.section_.name

def _root_.PeLink.Link.Part.isHandlers (p : Part) : Bool := p.section_.name == handlerList

/-- Whether a part belongs to a table that the writer sorts by address. -/
def isTable (p : Part) : Bool := x.isUnwind p || p.isHandlers

/-- The numbers of a part that lists exception handlers. -/
def listed (b : ByteArray) : Result (List Nat) := (List.range (b.size/4)).mapM fun i => CoreLink.field b (4*i) 4

/-- The exception handlers that the inputs register. -/
def handlers : Result (List Nat) := do
  let all ← (x.parts.toList.filter (·.isHandlers)).mapM fun p => do listed (← x.contents p)
  return all.flatten.mergeSort

/-- The last part that starts at or before an address. Its position is in `low..high`. -/
def partBefore (a low high : Nat) : Option Part :=
  if low < high then
    let mid := low+(high-low)/2
    if x.parts[mid]!.address ≤ a then partBefore a (mid+1) high else partBefore a low mid
  else if low = 0 then none else x.parts[low-1]?
termination_by high-low
decreasing_by all_goals omega

/-- A row of the exception directory. For ARM64 it does not say where the
function ends. Its unwind record does, or the row itself if it is packed. -/
def row (b : ByteArray) (a : Nat) : Result Unwind := do
  let start ← CoreLink.field b a 4
  match x.job.target with
  | .arm64 =>
    let data ← CoreLink.field b (a+4) 4
    if data%4 != 0 then return ⟨start,start+data/4%2048*4,data,true⟩
    let some p := x.partBefore data 0 x.parts.size | throw s!"no unwind record at {data}"
    return ⟨start,start+(← CoreLink.field p.section_.data (data-p.address) 4)%2^18*4,data,false⟩
  | _ => return ⟨start,← CoreLink.field b (a+4) 4,← CoreLink.field b (a+8) 4,false⟩

/-- The rows of the exception directory that the inputs ask for. -/
def rows : Result (List Unwind) := do
  let size := x.job.target.unwindStride
  let all ← (x.parts.toList.filter x.isUnwind).mapM fun p => label (x.describe p none) do
    let b ← x.contents p
    require (b.size%size == 0) "incomplete exception row"
    (List.range (b.size/size)).mapM fun i => x.row b (size*i)
  return all.flatten.mergeSort fun a b => decide (a.start ≤ b.start)

/-- The range of the parts that pass a test. -/
def extent (test : String → Bool) : Nat × Nat :=
  let ps := x.parts.toList.filter fun p => test p.section_.name && p.section_.size != 0
  match ps.head?, ps.getLast? with
  | some a, some b => (a.address,b.stop-a.address)
  | _, _ => (0,0)

/-- Address and size of the exception directory. The rows are neighbors, since
sections are in order of their names. -/
def exceptions : Nat × Nat := x.extent (isRows x.job)

/-! ## Symbols -/

/-- A row of the symbol table: a name for a place in an output section. -/
structure Row where
  name : String
  /-- The number of the output section, counted from one. -/
  number : Nat
  /-- The distance from its start. -/
  offset : Nat
  function : Bool
  /-- IMAGE_SYM_CLASS_*. -/
  storage : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Names of sections would only repeat the section table. Those in the linker's
own files, or that it adds to others in angle brackets, mean nothing to anyone else. -/
def shown (path : String) (sections : Array Section) (s : Symbol) (n : Nat) : Bool :=
  s.isGlobal || !path.startsWith "<" && !s.name.startsWith "<" && (sections[n]?).any fun t => t.name != s.name

def symbolRow (f : Nat) (o : ObjectFile) (s : Symbol) : Option Row :=
  match s.location with
  | .inside n => do
    let a ← x.index[(f,n)]?
    if !shown o.path o.sections s n || (o.sections[n]?).any (·.discardable) then none else
    let (number,start) ← x.around (a+s.value)
    return ⟨s.name,number,a+s.value-start,s.function,s.storage⟩
  | _ => none

/-- Every symbol that is in the image. -/
def rowsOfSymbols : List Row :=
  if !x.job.symbols then [] else
    ((x.resolved.files.toList.mapIdx fun f y => match y with
      | .object o => o.symbols.toList.filterMap (x.symbolRow f o)
      | .import _ => []).flatten)

def output (name : String) : Nat × Nat :=
  ((x.outputs.find? (·.name == name)).map fun o => (o.address,o.size)).getD (0,0)

/-- The thread-local directory, which the C runtime defines. -/
def threads : Nat × Nat := ((x.named (x.job.target.decorate "_tls_used")).map (·,4*x.job.target.width+8)).getD (0,0)

/-- By IMAGE_DIRECTORY_ENTRY_*. -/
def directories : List (Nat × Nat) :=
  let imports := x.extent fun n => n == ".idata$2" || n == ".idata$3"
  -- Without imports only the end of the table is left.
  let imports := if imports.2 ≤ 20 then (0,0) else imports
  let delays := x.extent fun n => n == ".didat$2" || n == ".didat$3"
  let m := x.job.target
  let config := match spot x.resolved (m.decorate "_load_config_used") with
    | some (f,n,p) => match x.index[(f,n)]?, x.resolved.files[f]? with
      | some a, some (.object o) => (a+p,((CoreLink.field o.sections[n]!.data p 4).toOption).getD 0)
      | _, _ => (0,0)
    | none => (0,0)
  let tls := x.threads
  [x.exports,imports,x.output ".rsrc",x.exceptions,(0,0),x.relocations,(0,0),(0,0),(0,0),tls,config,(0,0),
   x.extent (·.startsWith ".idata$5"),delays,(0,0),(0,0)]

end Plan

/-- The size of the optional header with 16 directories. -/
def optionalSize (m : Machine) : Nat := if m.width = 4 then 224 else 240

/-- The sections that belong in the image. -/
def livePieces (j : Job) (r : Resolved) : List (Piece × Section) :=
  (r.live j.collect fun s => j.debug && s.name.startsWith ".debug_").toList

/-- Add the section with the table of base relocations, if there are any. -/
def placeRelocations (x : Plan) : Result Plan :=
  if x.rebased.isEmpty then .ok x else do
    -- The loader could move a 64-bit image above 4 GiB.
    require (x.rebased.all (·.2 == x.job.target.rebase)) "a 32-bit address needs an image with a fixed base"
    let start := up x.job.sectionAlign ((x.outputs.back?.map fun o => o.address+o.size).getD x.headerSize)
    let table ← Tables.writeRelocations start x.rebased
    let n := table.directory.2
    return { x with outputs := x.outputs.push ⟨".reloc",0x42000040,start,n,n⟩, relocations := (start,n) }

/-- Add the section with the export directory, if anything is exported. -/
def placeExports (x : Plan) : Result Plan :=
  if x.job.exports.isEmpty then .ok x else do
    require (!x.names.contains ".edata") "an input has an export directory of its own"
    let start := up x.job.sectionAlign ((x.outputs.back?.map fun o => o.address+o.size).getD x.headerSize)
    let n := Tables.exportSize ⟨x.job.title,← x.offers⟩
    return { x with outputs := x.outputs.push ⟨".edata",0x40000040,start,n,n⟩, exports := (start,n) }

/-- Debug information, and everything else. -/
def apartFromDebug (gs : List Group) : List Group × List Group := gs.partition fun g => g.2.any (·.2.discardable)

/-- Place everything that is loaded, and leave the rest for later. -/
def begin_ (p : Prepared) : Plan × List Group :=
  let j := p.job
  let groups := group j p.resolved.files (livePieces j p.resolved)
  let blank : Plan := { job := j, resolved := p.resolved, records := p.records, headerSize := 0, outputs := #[], names := #[], parts := #[]
                        index := {}, entry := none, rebased := [], relocations := (0,0) }
  -- The headers are at address zero, and two more sections hold exports and base relocations.
  let (first,rest) := groups.partition (·.1 == headers)
  let count := (rest.filter fun g => g.2.any fun s => s.2.size != 0).length+2
  let x := placeGroups j blank first
  let x := { x with headerSize := up j.fileAlign (0x40+24+optionalSize j.target+40*count) }
  let (last,main) := apartFromDebug rest
  let x := placeGroups j x main
  let locals := x.parts.filter fun p => ownName j p.section_.name == ".tls"
  ({ x with template := do return ((← locals[0]?).address,(← locals.back?).stop) },last)

/-- The addresses of all that is loaded. -/
def loaded (p : Prepared) : Plan := (begin_ p).1

/-- Decide where everything goes. Base relocations come after all that is
loaded, and debug information last, so that neither moves what the other
describes. -/
def arrange (entry : Option String) (p : Prepared) : Result Plan := do
  let j := p.job
  let (x,last) := begin_ p
  let entryAt ← x.start entry
  let x ← placeExports x
  let rebased ← (if j.fixed then .ok [] else x.rebases)
  let x ← placeRelocations { x with entry := entryAt, rebased }
  if !(← x.corrections).isEmpty then
    require j.corrects "data of a DLL is used without `dllimport`, and pseudo relocations are off"
    require (x.named (j.target.decorate "_pei386_runtime_relocator")).isSome
      "data of a DLL is used without `dllimport`, and _pei386_runtime_relocator is missing"
  return placeGroups j x last

end PeLink.Link
