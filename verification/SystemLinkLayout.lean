import SystemLinkScan
import CoreLinkLayout

/-! Output sections and their addresses. Without a script a file offset is
the address minus the base of the image, so each load segment maps one
contiguous part of the file, and segments with different permissions never
share a page. SystemLinkScript places sections by a script instead. -/
namespace SystemLink
open Std

export CoreLink.Layout (alignUp)

/-- Load segments in address order. `sealed` becomes read-only after
relocation. -/
inductive Region where
  | headers | code | constant | sealed | data
  deriving DecidableEq, Repr, Inhabited

def Region.rank : Region → Nat
  | .headers => 0 | .code => 1 | .constant => 2 | .sealed => 3 | .data => 4

structure OutputSection where
  name : String
  kind : Nat
  flags : Nat
  align : Nat := 1
  stride : Nat := 0
  region : Region
  /-- Position within the region. -/
  order : Nat := 0
  /-- Atoms with their offsets in the section. -/
  pieces : Array (Nat × Nat) := #[]
  /-- Blocks that the linker makes, with their offsets and sizes. -/
  made : Array (String × Nat × Nat) := #[]
  /-- Bytes that a script asks for. -/
  data : Array (Nat × ByteArray) := #[]
  size : Nat := 0
  addr : Nat := 0
  offset : Nat := 0
  /-- The physical address, where a boot loader puts the contents. -/
  load : Nat := 0
  deriving Inhabited

def OutputSection.tls (s : OutputSection) := s.flags &&& 0x400 != 0
def OutputSection.zero (s : OutputSection) := s.kind == 8
/-- Occupies memory in the image itself. -/
def OutputSection.solid (s : OutputSection) := !(s.tls && s.zero)

/-- Fold the per-function and per-object names made by compilers into
the usual output name. Every other name is kept. -/
def outputName (name : String) : String :=
  let families := [".text",".rodata",".data.rel.ro",".data",".bss.rel.ro",".bss",".tdata",".tbss",".init_array",
    ".fini_array",".preinit_array",".ctors",".dtors",".gcc_except_table",".ldata",".lbss",".lrodata",".ltext",
    ".sdata",".sbss",".srodata",".ARM.exidx",".ARM.extab"]
  let once := [(".gnu.linkonce.t.",".text"),(".gnu.linkonce.r.",".rodata"),(".gnu.linkonce.d.rel.ro.",".data.rel.ro"),
    (".gnu.linkonce.d.",".data"),(".gnu.linkonce.b.",".bss"),(".gnu.linkonce.td.",".tdata"),(".gnu.linkonce.tb.",".tbss"),
    (".gnu.linkonce.armexidx.",".ARM.exidx"),(".gnu.linkonce.armextab.",".ARM.extab")]
  let base := match families.find? fun f => name == f || name.startsWith (f++".") with
    | some f => f
    | none => ((once.find? fun (p,_) => name.startsWith p).map (·.2)).getD name
  match base with
  | ".ctors" => ".init_array"
  | ".dtors" => ".fini_array"
  | ".bss.rel.ro" => ".data.rel.ro"
  | s => s

/-- Smaller priorities run first. Old .ctors sections count down, and
entries without a number come last. -/
def priority (name : String) : Nat :=
  let number := fun (p : String) => (name.dropPrefix? p).bind fun s => s.toString.toNat?
  match (number ".init_array.").or (number ".fini_array.") with
  | some n => min n 65536
  | none => ((number ".ctors.").or (number ".dtors.")).elim 65536 fun n => 65535-n

private def isArray (name : String) := [".preinit_array",".init_array",".fini_array"].contains name

/-- Old constructor tables are walked from the end, unlike arrays. -/
def backwards (c : Contribution) : Bool :=
  let is := fun p => c.name == p || c.name.startsWith (p++".")
  is ".ctors" || is ".dtors"

/-- Reverse a table of words together with its relocations. -/
def reversed (c : Contribution) (w := 8) : Contribution :=
  let n := c.size
  {c with
    data := ⟨Array.ofFn (n := n) fun i => c.data.data[n-w-i.val/w*w+i.val%w]!⟩
    relocs := c.relocs.map fun r => {r with offset := n-w-r.offset/w*w+r.offset%w}}

private def region (relro : Bool) (name : String) (c : Contribution) : Region × Nat :=
  if c.writes then
    let fixed := c.tls || isArray name || [".data.rel.ro",".jcr",".toc"].contains name
    if fixed && relro then
      (.sealed,if c.tls then 0 else if isArray name then 1 else if name == ".toc" then 6 else 2)
    else (.data,if c.tls then 0 else if isArray name then 1 else if c.zero && !fixed then 9 else 4)
  else if c.code then (.code,if name == ".init" then 0 else if name == ".fini" then 9 else 5)
  else if c.kind == 7 then (.headers,1)
  else (.constant,if name == ".eh_frame" then 8 else if name == ".gcc_except_table" then 9 else 4)

/-- Names of the sections that the linker makes. Contents from an input
would have to be merged with them. -/
def reserved : List String :=
  [".interp",".gnu.hash",".hash",".dynsym",".dynstr",".gnu.version",".gnu.version_d",".gnu.version_r",".rela.dyn",".relr.dyn",
   ".rela.plt",".plt",".plt.sec",".eh_frame_hdr",".sframe",".dynamic",".got",".got.plt",".dynrelro",".dynbss",".shstrtab"]

/-- Place code so that no fragile sequence lies at the end of a page. -/
def carefully (low : Nat) : List Contribution → List (Nat × Nat)
  | [] => []
  | c::rest =>
    let first := alignUp low c.align
    let start := (((List.range (4096/c.align)).map fun i => first+c.align*i).find? fun a =>
      AArch64.sturdy c.data 0 c.size a).getD first
    (start,c.size) :: carefully (start+c.size) rest

/-- What `--sort-section` orders. Everything else is code that runs in pieces, a table that some code walks, or a section of the program's
own, which GNU ld leaves in the order of the inputs. -/
def sortable (name : String) : Bool :=
  [".text",".rodata",".data",".data.rel.ro",".bss",".tdata",".tbss",".ltext",".lrodata",".ldata",".lbss"].contains name

/-- The atoms of an output section in the order that `--sort-section` asks for. -/
def arranged (p : Plan) (s : OutputSection) (atoms : Array Nat) : Array Nat :=
  match if sortable s.name then p.options.order else none with
  | none => atoms
  | some .name => (atoms.toList.mergeSort fun a b => decide (p.atoms[a]!.data.name ≤ p.atoms[b]!.data.name)).toArray
  | some .alignment => (atoms.toList.mergeSort fun a b => decide (p.atoms[b]!.data.align ≤ p.atoms[a]!.data.align)).toArray

/-- Group the contributions by output name, permission and TLS use. -/
def collect (p : Plan) : Result (Array OutputSection) := do
  let w := p.machine.word
  let mut out : Array OutputSection := #[]
  let mut members : Array (Array Nat) := #[]
  let mut at_ : HashMap (String × Nat) Nat := {}
  for i in [:p.atoms.size] do
    let c := p.atoms[i]!.data
    let name := outputName c.name
    let flags := c.flags &&& 0x407
    require (!reserved.contains name)
      s!"{p.link.source.files[p.atoms[i]!.file]!.path}: input section {name} is reserved for the linker"
    require (!c.tls || c.writes) s!"read-only thread-local section {c.name}"
    let zero := c.zero && name != ".data.rel.ro"
    let n := match at_[(name,flags)]? with
      | some n => n
      | none => out.size
    if n == out.size then
      let (region,order) := region p.options.relro name c
      let order := if c.tls && zero then order+0 else order
      out := out.push {name, kind := if zero then 8 else if isArray name then
          (if name == ".init_array" then 14 else if name == ".fini_array" then 15 else 16)
          else if c.kind == 7 || p.machine.unwindTable == some c.kind then c.kind else 1, flags, region, order, stride := if isArray name then w else 0}
      members := members.push #[]
      at_ := at_.insert (name,flags) n
    else if !zero && out[n]!.zero then
      let (region,order) := region p.options.relro name {c with kind := 1}
      out := out.modify n fun s => {s with kind := 1, region, order}
    members := members.modify n (·.push i)
  -- An unwind table of ARM is searched by address, so it has the order of the code.
  let table := out.any fun s => p.machine.unwindTable == some s.kind
  let mut rank : HashMap (Nat × Nat) Nat := {}
  if table then
    for (_,ms) in (out.zip members).toList.mergeSort fun a b => decide (a.1.order ≤ b.1.order) do
      for i in ms do
        if p.atoms[i]!.data.code then rank := rank.insert (p.atoms[i]!.file,p.atoms[i]!.data.index) rank.size
  for n in [:out.size] do
    let s := out[n]!
    let order := if isArray s.name then
        (members[n]!.toList.mergeSort fun a b =>
          decide (priority p.atoms[a]!.data.name ≤ priority p.atoms[b]!.data.name)).toArray
      else if p.machine.unwindTable == some s.kind then
        (members[n]!.toList.mergeSort fun a b =>
          let place := fun i => rank.getD (p.atoms[i]!.file,p.atoms[i]!.data.link) 0
          decide (place a ≤ place b)).toArray
      else arranged p s members[n]!
    let mut align := if s.name == ".eh_frame" then w else 1
    -- With whole pages, the place of an instruction in its page is known here.
    let careful := p.options.erratum && s.flags &&& 4 != 0
    if careful then align := 4096
    for i in order do
      let c := p.atoms[i]!.data
      require (!isArray s.name || c.size%w == 0) s!"invalid size of {c.name}"
      align := max align c.align
    let contents := order.toList.map fun i => p.atoms[i]!.data
    let spans := if careful then carefully 0 contents else
      CoreLink.Layout.place 0 (contents.map fun c => (c.size,c.align))
    let pieces := order.zipWith (fun i span => (i,span.1)) spans.toArray
    -- The unwinder reads records up to a zero length word.
    let size := CoreLink.Layout.stop 0 spans + if s.name == ".eh_frame" then 4 else 0
    out := out.set! n {s with pieces, size, align}
  return out

/-- A block that the linker makes itself. -/
def generated (name : String) (kind flags align size stride : Nat) (region : Region) (order : Nat) : OutputSection :=
  {name, kind, flags, align, stride, region, order, size, made := #[(name,0,size)]}

structure Segment where
  kind : Nat
  flags : Nat
  offset : Nat
  addr : Nat
  filesz : Nat
  memsz : Nat
  align : Nat
  load : Nat
  deriving Inhabited, Repr

structure Layout where
  /-- The address of the file header, if a segment holds it. -/
  base : Nat
  sections : Array OutputSection
  /-- The section with this name, or which holds this linker-made block. -/
  at_ : HashMap String Nat
  /-- The address and size of each named section or linker-made block. -/
  parts : HashMap String (Nat × Nat)
  /-- The address of each atom of the plan. -/
  atoms : Array Nat
  /-- The file offset of each atom. -/
  offsets : Array Nat
  located : HashMap (Nat × Nat) Nat
  segments : Array Segment
  /-- Where the TLS template starts and its extent in memory. -/
  template : Nat
  thread : Nat
  /-- The address that offsets for `__tls_get_addr` count from. -/
  block : Nat
  /-- End of all loaded file contents. -/
  fileEnd : Nat
  /-- Symbols that a script defines. -/
  defined : HashMap String Nat := {}
  deriving Inhabited

def Layout.has (l : Layout) (name : String) : Bool := l.parts.contains name
def Layout.addr (l : Layout) (name : String) : Nat := ((l.parts[name]?).map (·.1)).getD 0
def Layout.size (l : Layout) (name : String) : Nat := ((l.parts[name]?).map (·.2)).getD 0
def Layout.stop (l : Layout) (name : String) : Nat := l.addr name + l.size name

/-- The file offset of an address in a linker-made block. -/
def Layout.offset (l : Layout) (name : String) : Nat :=
  ((l.at_[name]?).map fun i => l.addr name - l.sections[i]!.addr + l.sections[i]!.offset).getD 0

/-- Index finished sections by name and by atom. -/
def Layout.make (p : Plan) (base headers : Nat) (sections : Array OutputSection) (segments : Array Segment)
    (tlsAlign : Nat) : Layout := Id.run do
  let mut at_ := {}
  let mut parts := {}
  let mut atoms := Array.replicate p.atoms.size 0
  let mut offsets := Array.replicate p.atoms.size 0
  let mut located := {}
  let mut fileEnd := headers
  for i in [:sections.size] do
    let s := sections[i]!
    if !at_.contains s.name then
      at_ := at_.insert s.name i
      parts := parts.insert s.name (s.addr,s.size)
    for (a,off) in s.pieces do
      atoms := atoms.set! a (s.addr+off)
      offsets := offsets.set! a (s.offset+off)
      located := located.insert (p.atoms[a]!.file,p.atoms[a]!.data.index) (s.addr+off)
    if !s.zero then fileEnd := max fileEnd (s.offset+s.size)
  for i in [:sections.size] do
    for (name,off,size) in sections[i]!.made do
      at_ := at_.insert name i
      parts := parts.insert name (sections[i]!.addr+off,size)
  let (template,thread) := match segments.find? (·.kind == 7) with
    | some s => (s.addr,p.options.machine.threadPointer s.addr s.memsz tlsAlign)
    | none => (0,0)
  return {base, sections, at_, parts, atoms, offsets, located, segments, template, thread, fileEnd
          block := template+p.options.machine.blockBias}

private def order (a b : OutputSection) : Bool :=
  let key := fun (s : OutputSection) => (s.region.rank*16+s.order)*4 + (if s.tls && s.zero then 1 else 0) +
    -- Zero-filled data comes last in its segment.
    (if s.zero && !s.tls && s.region == .data then 2 else 0)
  decide (key a ≤ key b)

def headerCount (o : Options) (ss : Array OutputSection) : Nat :=
  let has := fun (p : OutputSection → Bool) => if ss.any p then 1 else 0
  let loads := ([.code,.constant,.sealed,.data].filter fun r => ss.any fun s => s.region == r && s.solid).length
  -- The first load and the stack are always there.
  2 + loads + (if o.static then 0 else 1) + (if o.interp.isSome then 2 else 0) + (ss.filter (·.kind == 7)).size + has (fun s => o.machine.unwindTable == some s.kind) +
    has (·.name == propertyName) + has (·.name == ".eh_frame_hdr") + has (·.name == ".sframe") + has (·.tls) + has (fun s => s.region == .sealed && s.solid)

/-- Assign addresses in one pass over the ordered sections. -/
def arrange (o : Options) (p : Plan) (input : Array OutputSection) : Result Layout := do
  let ordered := (input.toList.mergeSort order).toArray
  -- The template begins at a multiple of its alignment, so that offsets
  -- within it have the alignment asked for by each variable.
  let tlsAlign := ordered.foldl (fun a s => if s.tls then max a s.align else a) 1
  let mut firstTls := true
  let mut aligned := #[]
  for s in ordered do
    if s.tls && firstTls then
      aligned := aligned.push {s with align := tlsAlign}
      firstTls := false
    else aligned := aligned.push s
  let page := aligned.foldl (fun a s => max a s.align) o.pageSize
  let base := o.base.getD (if o.kind.pic then 0 else alignUp 0x400000 page)
  require (base%page == 0) "the image base is not a multiple of the page size"
  let count := headerCount o aligned
  let start := o.machine.format.header
  let table := o.machine.headers count
  let mut pos := base+table
  let mut region := Region.headers
  let mut tlsEnd := 0
  let mut placed := #[]
  for s in aligned do
    if s.region != region then
      pos := alignUp pos page
      region := s.region
    if s.tls && s.zero then
      -- Zero-filled TLS has a place in the template but none in memory.
      let addr := alignUp (max pos tlsEnd) s.align
      placed := placed.push {s with addr, offset := addr-base, load := addr}
      tlsEnd := addr+s.size
    else
      let addr := alignUp pos s.align
      placed := placed.push {s with addr, offset := addr-base, load := addr}
      pos := addr+s.size
      if s.tls then tlsEnd := pos
  let ss := placed
  let mut segments : Array Segment := #[]
  let seg := fun (kind flags align : Nat) (xs : Array OutputSection) =>
    let start := (xs[0]!).addr
    let files := xs.filter fun s => !s.zero
    let stop := files.foldl (fun n s => max n (s.addr+s.size)) start
    let mem := xs.foldl (fun n s => max n (s.addr+s.size)) start
    Segment.mk kind flags (start-base) start (stop-start) (mem-start) align start
  if o.interp.isSome then
    segments := segments.push ⟨6,4,start,base+start,table-start,table-start,o.machine.word,base+start⟩
    segments := segments.push (seg 3 4 1 (ss.filter (·.name == ".interp")))
  let heads := ss.filter (·.region == .headers)
  let stop := heads.foldl (fun n s => max n (s.addr+s.size)) (base+table)
  segments := segments.push ⟨1,4,0,base,stop-base,stop-base,page,base⟩
  for r in [Region.code,.constant,.sealed,.data] do
    let xs := ss.filter fun s => s.region == r && s.solid
    if xs.isEmpty then continue
    let flags := 4 ||| (if r.rank ≥ 3 then 2 else 0) ||| (if xs.any fun s => s.flags &&& 4 != 0 then 1 else 0)
    let s := seg 1 flags page xs
    -- The loader protects whole pages, so this load has to fill its last.
    segments := segments.push (if r == .sealed then {s with memsz := alignUp (s.addr+s.memsz) page - s.addr} else s)
  if !o.static then segments := segments.push (seg 2 6 o.machine.word (ss.filter (·.name == ".dynamic")))
  for s in ss do
    if s.kind == 7 then segments := segments.push (seg 4 4 s.align #[s])
  for s in ss do
    if s.name == propertyName then segments := segments.push (seg 0x6474e553 4 s.align #[s])
    if o.machine.unwindTable == some s.kind then segments := segments.push (seg 0x70000001 4 4 #[s])
    if s.name == ".eh_frame_hdr" then segments := segments.push (seg 0x6474e550 4 4 #[s])
    if s.name == ".sframe" then segments := segments.push (seg 0x6474e554 4 s.align #[s])
  let tls := ss.filter (·.tls)
  if !tls.isEmpty then segments := segments.push (seg 7 4 tlsAlign tls)
  segments := segments.push ⟨0x6474e551,if o.execStack then 7 else 6,0,0,0,o.stack,16,0⟩
  let guarded := ss.filter fun s => s.region == .sealed && s.solid
  if !guarded.isEmpty then
    let s := seg 0x6474e552 4 1 guarded
    segments := segments.push {s with memsz := alignUp (s.addr+s.memsz) page - s.addr}
  require (segments.size == count) "inconsistent program header count"
  return Layout.make p base (stop-base) ss segments tlsAlign

end SystemLink
