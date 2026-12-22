import LinkUnique
import IndexedList
import LinkReferenceFill
import LinkReferenceNameIndex
import LinkReferenceStore
import LinkAudit

/-! A static ELF64 executable with packed output sections and shared loads.
The linker builds the directory itself. File offsets below are ELF64
structure offsets. -/
namespace LinkReference
open LinkPlan LinkObjects Relr.Elf Relr.Mapping

def Packing.Region.load (r : Packing.Region) : Segment :=
  ⟨1,r.file,r.addr,r.backed-r.addr,r.stop-r.addr⟩

structure Program where
  segment : Segment
  flags : Nat
  align : Nat
  physical : Nat

/-- A final non-writable file page cannot rely on the kernel to clear
bytes after p_filesz. A zero-only load maps anonymous pages directly. -/
def Program.SafeTail (h : Program) : Prop :=
  h.flags = 6 ∨ h.segment.filesz = 0 ∨ h.segment.filesz = h.segment.memsz ∨
    (h.segment.vaddr + h.segment.filesz) % page = 0

instance (h : Program) : Decidable h.SafeTail := by unfold Program.SafeTail; infer_instance

/-- A non-scripted row has equal virtual and physical addresses. -/
@[simp] def Program.linear (s : Segment) (flags align : Nat) : Program := ⟨s,flags,align,s.vaddr⟩

@[simp] def Packing.Region.program (r : Packing.Region) : Program :=
  ⟨r.load,r.perm,page,r.physical⟩

/-- Both views describe the same aligned bytes in the read-only header LOAD. -/
def propertyPrograms (data : List Nat) (off : Nat) : List Program :=
  if data.isEmpty then [] else
    let n := data.length
    [Program.linear ⟨4,off,origin + off,n,n⟩ 4 8,Program.linear ⟨0x6474e553,off,origin + off,n,n⟩ 4 8]

/-- Each output note section has one read-only PT_NOTE view. The
underlying bytes are owned by the ordinary read-only PT_LOAD. -/
def noteProgram (s : Packing.OutputSection) : Program :=
  let n := s.placed.stop - s.placed.addr
  Program.linear ⟨4,s.file,s.placed.addr,n,n⟩ 4 s.placed.group.align

def notePrograms (os : List Packing.OutputSection) :=
  (os.filter (·.placed.group.first.note)).map noteProgram

def sectionNotes (j : Job) :=
  if j.options.script.isSome then [] else notePrograms (outputs j)

theorem section_note_count (j : Job) : (sectionNotes j).length = noteCount j := by
  unfold sectionNotes noteCount
  split
  · rfl
  rw [← output_groups j,List.filter_map]
  simp [notePrograms,Function.comp_def]

/-- The attributes describe the required ISA. They do not contribute
bytes to the memory image. -/
def attributePrograms (data : List Nat) (off : Nat) : List Program :=
  if data.isEmpty then [] else
    [Program.linear ⟨0x70000003,off,0,data.length,data.length⟩ 4 1]

@[inline] def programs (j : Job) (noteOff : Nat := noteStart j) : List Program :=
  [Program.linear ⟨1,0,headerBase j,beginAt j,beginAt j⟩ 4 page] ++
  (regions j).map (fun r => r.program) ++
  [Program.linear ⟨0x6474e551,0,0,0,0⟩ 6 16] ++
  (propertyPrograms j.propertyBytes noteOff ++ sectionNotes j ++
   attributePrograms j.options.riscvAttributes (fileEnd j))

theorem program_count (j : Job) : (programs j).length = phCount j := by
  cases h : j.propertyBytes.isEmpty <;>
    cases a : j.options.riscvAttributes.isEmpty <;>
    simp [programs,propertyPrograms,attributePrograms,section_note_count,region_count,phCount,Job.extraHeaders,
      Job.propertyCount,h,a] <;> omega

def programCells (p : Nat) (d : Program) : List Cell :=
  let s := d.segment
  [⟨p,4,s.kind⟩,⟨p+4,4,d.flags⟩,⟨p+8,8,s.offset⟩,⟨p+16,8,s.vaddr⟩,
   ⟨p+24,8,d.physical⟩,⟨p+32,8,s.filesz⟩,⟨p+40,8,s.memsz⟩,⟨p+48,8,d.align⟩]

def elfIdent (osabi : Nat) := 0x00010102464c457f + 2^56 * osabi

theorem elfIdent_magic (osabi : Nat) : elfIdent osabi % 2^56 = 0x00010102464c457f := by
  rw [elfIdent,Nat.add_mul_mod_self_left]

/-- The escape values for the directory size and the name table differ. -/
def countField (n : Nat) := if n < 0xff00 then n else 0
def nameField (i : Nat) := if i < 0xff00 then i else 0xffff

def elfHeader (osabi entryPoint phnum shoff shnum : Nat) (kind : Nat := 2)
    (machine : Nat := 62) (flags : Nat := 0) : List Cell :=
  [⟨0,8,elfIdent osabi⟩,⟨8,8,0⟩,⟨16,2,kind⟩,⟨18,2,machine⟩,⟨20,4,1⟩,
   ⟨24,8,entryPoint⟩,⟨32,8,64⟩,⟨40,8,shoff⟩,⟨48,4,flags⟩,⟨52,2,64⟩,
   ⟨54,2,56⟩,⟨56,2,phnum⟩,⟨58,2,64⟩,⟨60,2,countField shnum⟩,⟨62,2,nameField (shnum-1)⟩]

def sectionCells (p name kind flags addr start size link info align stride : Nat) : List Cell :=
  [⟨p,4,name⟩,⟨p+4,4,kind⟩,⟨p+8,8,flags⟩,⟨p+16,8,addr⟩,⟨p+24,8,start⟩,
   ⟨p+32,8,size⟩,⟨p+40,4,link⟩,⟨p+44,4,info⟩,⟨p+48,8,align⟩,⟨p+56,8,stride⟩]

def pool (names : List Name) := 0 :: names.flatMap (fun n => n ++ [0])

def literalCells (p : Nat) (xs : List Nat) :=
  xs.indexed.map fun (i,x) => Cell.mk (p+i) 1 x

structure Symbol where
  name : Name
  info : Nat
  shndx : Nat
  value : Nat
  size : Nat
  other : Nat
  deriving DecidableEq, Hashable

def uniqueGlobals (rows : List Symbol) := rows.eraseDups
def indexedGlobals (rows : List Symbol) := LinkUnique.first rows

@[csimp] theorem uniqueGlobals_exact : uniqueGlobals = indexedGlobals := by
  funext xs
  exact (LinkUnique.first_eq xs).symm

def label (j : Job) (name : Name) (info shndx value size : Nat) : Symbol :=
  ⟨name,info,shndx,value,size,j.other name info⟩

/-- An absolute symbol uses SHN_ABS and a zero auxiliary word.
A physical section numbered 0xfff1 uses SHN_XINDEX and a nonzero word. -/
def sectionField (i : Nat) := if i == inputAbs then shnAbs else nameField i

def sectionWord (i : Nat) := if i == inputAbs || i < 0xff00 then 0 else i

def symbolRow (namePos p : Nat) (s : Symbol) : List Cell :=
  [⟨p,4,namePos⟩,⟨p+4,1,s.info⟩,⟨p+5,1,s.other⟩,⟨p+6,2,sectionField s.shndx⟩,
   ⟨p+8,8,s.value⟩,⟨p+16,8,s.size⟩]

def symbolCells (names : List Name) (p : Nat) (s : Symbol) : List Cell :=
  symbolRow (nameOffset s.name names) p s

def partLabelsWith (j : Job) (find : LinkPlan.Resolve) (p : Part) (index addr : Nat) : List Symbol :=
  p.labels.filterMap fun sym =>
    if labelMatchesBy find p sym then
      some (label j sym.name sym.info (index+1) (addr+sym.value) sym.size)
    else none

def partLabels (j : Job) := partLabelsWith j (LinkResolve.lookup j.source.input)

def sectionLabels (j : Job) (placed : List Slot := slots j) : List Symbol :=
  let view := j.forLabels
  let index := LinkResolve.winners view.source.input
  placed.flatMap fun s => partLabelsWith view index.find s.part s.index s.base.address

/-- Merge the visibility requests of all files once for a large table. -/
structure Visibility where
  find : List Nat → Nat

def visibilities (j : Job) : Visibility := ⟨j.visibility⟩

def indexedVisibilities (j : Job) : Visibility :=
  let requests := Std.HashSet.ofList ((LinkResolve.select j.source.input).flatMap LinkResolve.Object.visibility)
  ⟨fun name =>
    if j.options.concealed name then 2
    else if requests.contains (name,1) then 1
    else if requests.contains (name,2) then 2
    else if requests.contains (name,3) || j.options.marked name then 3 else 0⟩

@[csimp] theorem visibilities_indexed : visibilities = indexedVisibilities := by
  funext j
  simp only [visibilities,indexedVisibilities,Std.HashSet.contains_ofList]
  rfl

def partLabelsBy (other : List Nat → Nat) (find : LinkPlan.Resolve) (p : Part) (index addr : Nat) :
    List Symbol :=
  p.labels.filterMap fun sym =>
    if labelMatchesBy find p sym then
      some ⟨sym.name,sym.info,index+1,addr+sym.value,sym.size,if sym.info / 16 = 0 then 0 else other sym.name⟩
    else none

def indexedLabels (j : Job) (placed : List Slot := slots j) : List Symbol :=
  let view := j.forLabels
  let index := LinkResolve.winners view.source.input
  let seen := visibilities view
  placed.flatMap fun s => partLabelsBy seen.find index.find s.part s.index s.piece.addr

@[csimp] theorem sectionLabels_indexed : @sectionLabels = @indexedLabels := rfl

def absolutes (j : Job) : List Symbol :=
  j.absolute.filterMap fun a =>
    if a.symbol.name.isEmpty then none
    else some (label j a.symbol.name a.symbol.info inputAbs a.symbol.value a.symbol.size)

def assignedLabel (j : Job) (a : Assignment) : Symbol :=
  label j a.name.bytes 16 a.index a.value 0

@[inline] def labels (j : Job) : List Symbol :=
  sectionLabels j ++ absolutes j ++ j.options.definitions.map (assignedLabel j)

/-- The ELF metadata surrounds the load contributions. Fall-through
instructions in alignment gaps also have fixed file offsets. The writer
checks that no input field can overlap any of these cells. -/
structure Directory where
  body : Nat
  limit : Nat
  shoff : Nat
  shnum : Nat
  head : List Cell
  tail : List Cell
  fill : List Cell

def Directory.cells (d : Directory) := d.head ++ (d.fill ++ d.tail)
def Directory.size (d : Directory) := d.shoff + d.shnum*64

inductive SectionContent where
  | input (note : Bool)
  | attributes

/-- The common directory representation for input sections, TLS
templates and file metadata. The symbol table has a separate row. -/
structure AllocSection where
  name : Name
  zeroFill : Bool
  flags : Nat
  addr : Nat
  file : Nat
  size : Nat
  alignment : Nat
  array : Option LinkArrays.Family
  content : SectionContent
  link : Nat

def Packing.OutputSection.row (s : Packing.OutputSection) : AllocSection :=
  let g := s.placed.group
  ⟨g.name,g.zero,g.first.flags &&& outputMask,s.placed.addr,s.file,s.placed.stop-s.placed.addr,g.align,LinkArrays.family g.first.name,.input g.first.note,0⟩

/-- sh_link is a one-based output index. A runtime image can have
TLS rows before the ordinary sections. When several records share an
output, point at the section associated with its first record. -/
def Packing.linkIndex (os : List Packing.OutputSection) (skip : Nat) (s : Packing.OutputSection) : Nat :=
  match s.placed.group.first.block.linkOrder with
  | none => 0
  | some id =>
    let owner := os.indexed.find? fun (_,o) =>
      o.placed.group.parts.any fun p => p.block.id == id
    (owner.map fun pair => skip + pair.1 + 1).getD 0

def Packing.linkedRow (os : List Packing.OutputSection) (skip : Nat) (s : Packing.OutputSection) :=
  {s.row with link := Packing.linkIndex os skip s}

def propertySections (data : List Nat) (off : Nat) : List AllocSection :=
  if data.isEmpty then [] else
    [⟨LinkProperty.name,false,2,origin + off,off,data.length,8,none,.input true,0⟩]

def attributeSection (data : List Nat) (off : Nat) : AllocSection :=
  ⟨LinkReserved.ascii ".riscv.attributes",false,0,0,off,data.length,1,none,.attributes,0⟩

def attributeSections (data : List Nat) (off : Nat) : List AllocSection :=
  if data.isEmpty then [] else [attributeSection data off]

/-- Keep section indices of payload symbols stable. -/
@[inline] def allocatedRows (j : Job) (noteOff : Nat := noteStart j) :=
  (outputs j).map (Packing.linkedRow (outputs j) 0) ++
  (propertySections j.propertyBytes noteOff ++ attributeSections j.options.riscvAttributes (fileEnd j))

/-- Shape of the non-loaded ELF directory. Index zero in each
directory is a reserved null row. -/
structure OutputTables where
  allocated : List AllocSection
  symbols : List Symbol
  firstGlobal : Nat
  start : Nat
  attributes : List Nat

def OutputTables.symoff (t : OutputTables) : Nat :=
  if t.attributes.isEmpty then t.start else (t.start+t.attributes.length+7)/8*8

theorem OutputTables.space (t : OutputTables) : t.start + t.attributes.length ≤ t.symoff := by
  unfold symoff
  split
  · rename_i e
    simp [List.isEmpty_iff.mp e]
  omega

@[inline] def localRows (j : Job) := (labels j).filter (fun s => s.info < 16)

/-- Preserve local multiplicity. Two weak slots can describe the exact
same winner, in which case only one global row should reach the map. -/
@[inline] def globalRows (j : Job) := uniqueGlobals ((labels j).filter (fun s => s.info ≥ 16))

@[inline] def outputTables (j : Job) (noteOff : Nat := noteStart j) : OutputTables :=
  let locals := localRows j
  let ordered := locals ++ globalRows j
  ⟨allocatedRows j noteOff,⟨[],0,0,0,0,0⟩ :: ordered,locals.length+1,fileEnd j,j.options.riscvAttributes⟩

structure SectionHeader where
  name : Name
  kind : Nat
  flags : Nat
  addr : Nat
  start : Nat
  size : Nat
  link : Nat
  info : Nat
  alignment : Nat
  stride : Nat

def SectionHeader.row (h : SectionHeader) (namePos p : Nat) :=
  sectionCells p namePos h.kind h.flags h.addr h.start h.size h.link h.info h.alignment h.stride

def SectionHeader.cells (h : SectionHeader) (names : List Name) (p : Nat) :=
  h.row (nameOffset h.name names) p

namespace OutputTables

/-- STB_GNU_UNIQUE is a GNU extension. Only published rows determine
the OS ABI, so unselected archives and collected definitions cannot set it. -/
def osabi (t : OutputTables) : Nat :=
  if t.symbols.any (fun s => s.info / 16 == 10) then 3 else 0

def names (t : OutputTables) := t.symbols.tail.map Symbol.name

def str (t : OutputTables) := t.symoff + t.symbols.length * 24

def shstr (t : OutputTables) := t.str + (pool t.names).length

def nullHeader : SectionHeader := ⟨[],0,0,0,0,0,0,0,0,0⟩

def allocatedHeader (s : AllocSection) : SectionHeader :=
  let kind := match s.content with
    | .input note => if note then 7 else if s.zeroFill then 8 else LinkArrays.code s.array
    | .attributes => 0x70000003
  ⟨s.name,kind,s.flags,s.addr,s.file,s.size,
    s.link,0,s.alignment,if s.array.isSome then 8 else 0⟩

/-- Allocate an auxiliary index row per symbol precisely when the
allocated sections reach SHN_LORESERVE. The directory itself may need
escapes earlier, because it includes non-allocated tables as well. -/
def wide (t : OutputTables) : Bool := t.allocated.length ≥ 0xff00

def count (t : OutputTables) := t.allocated.length + 4 + t.wide.toNat

def encodable (t : OutputTables) :=
  let n := t.allocated.length
  t.count < 2^32 && t.symbols.all fun s => s.shndx == inputAbs || s.shndx ≤ n

def firstHeader (t : OutputTables) : SectionHeader :=
  {nullHeader with
    size := if t.count < 0xff00 then 0 else t.count
    link := if t.count-1 < 0xff00 then 0 else t.count-1}

def indexName := ".symtab_shndx".toList.map Char.toNat

def nameList (t : OutputTables) :=
  t.allocated.map AllocSection.name ++
    [".symtab",".strtab",".shstrtab"].map (fun n => n.toList.map Char.toNat) ++
    (if t.wide then [indexName] else [])

def symtab (t : OutputTables) : SectionHeader :=
  ⟨".symtab".toList.map Char.toNat,2,0,0,t.symoff,t.symbols.length*24,
    t.allocated.length+2,t.firstGlobal,8,24⟩

def strtab (t : OutputTables) : SectionHeader :=
  ⟨".strtab".toList.map Char.toNat,3,0,0,t.str,(pool t.names).length,0,0,1,0⟩

def shstrtab (t : OutputTables) : SectionHeader :=
  ⟨".shstrtab".toList.map Char.toNat,3,0,0,t.shstr,(pool t.nameList).length,0,0,1,0⟩

def indexStart (t : OutputTables) := (t.shstr + (pool t.nameList).length + 7) / 8 * 8

def indexHeader (t : OutputTables) : SectionHeader :=
  ⟨indexName,18,0,0,t.indexStart,t.symbols.length*4,t.allocated.length+1,0,4,4⟩

def indexHeaders (t : OutputTables) := if t.wide then [t.indexHeader] else []

def headers (t : OutputTables) : List SectionHeader :=
  t.firstHeader :: t.allocated.map allocatedHeader ++
    ([t.symtab,t.strtab] ++ t.indexHeaders ++ [t.shstrtab])

def shoff (t : OutputTables) :=
  t.indexStart + (if t.wide then (t.symbols.length*4+7)/8*8 else 0)

def indexCells (t : OutputTables) :=
  if t.wide then t.symbols.indexed.map fun (i,s) => Cell.mk (t.indexStart+i*4) 4 (sectionWord s.shndx)
  else []

def cellsWithHeaders (t : OutputTables) (headers : List SectionHeader) :=
  let strings := t.names
  let sections := t.nameList
  let symName := NameIndex.lookup strings
  let secName := NameIndex.lookup sections
  let start := t.shoff
  let syms := t.symbols.indexed.flatMap fun (i,s) => symbolRow (symName.find s.name) (t.symoff+i*24) s
  let rows := headers.indexed.flatMap fun (i,s) => s.row (secName.find s.name) (start+i*64)
  literalCells t.start t.attributes ++ syms ++ literalCells t.str (pool strings) ++ literalCells t.shstr (pool sections) ++ t.indexCells ++ rows

def cells (t : OutputTables) := t.cellsWithHeaders t.headers

end OutputTables

/-- ELFv2 function labels carry a local entry offset above the visibility
bits. The resolver selects the visibility, the winning input label
supplies the offset. Preserve the ordering of local and global rows. -/
def entryBits (j : Job) (placed : List Slot) (row : Symbol) : Nat :=
  let found := placed.findSome? fun s => do
    guard (s.index+1 == row.shndx)
    s.part.labels.find? fun sym =>
      sym.name == row.name && sym.info == row.info && s.base.address+sym.value == row.value &&
        labelMatches j s.part sym
  ((found.map (·.other)).getD 0)/32*32

def withEntry (j : Job) (placed : List Slot) (row : Symbol) : Symbol :=
  if row.info%16 == 2 then {row with other := row.other + entryBits j placed row} else row

def OutputTables.abi (t : OutputTables) (j : Job) (machine : Nat) : OutputTables :=
  {t with symbols := if machine == 21 then t.symbols.map (withEntry j (slots j)) else t.symbols}

@[inline] def directory (j : Job) (machine : Nat := 62) (flags : Nat := 0) : Directory :=
  let t := outputTables j
  let count := t.count
  let hdr := elfHeader t.osabi (target (layout j) j.start) (programs j).length t.shoff count 2 machine flags
  let ph := (programs j).indexed.flatMap fun (i,d) => programCells (64+i*56) d
  let tail := (t.abi j machine).cells
  let fill := ScriptFill.padding (outputs j) (slots j) machine
  ⟨beginAt j,t.start,t.shoff,count,hdr ++ ph ++ literalCells (noteStart j) j.propertyBytes,tail,fill⟩

end LinkReference
