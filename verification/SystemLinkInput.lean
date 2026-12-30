import SystemLinkRules
import LinkProperty
import RelrObjects
import LinkCrel
import RelrNumber

/-! Relocatable objects and shared libraries as the linker sees them.
Section names, types and flags are kept as found, without a list of
expected families. -/
namespace SystemLink
open Relr.Elf Relr.Elf.Objects

deriving instance Inhabited for Relr.Elf.Objects.Symbol

structure Reloc where
  offset : Nat
  code : Nat
  /-- Index into the symbol table of the object. -/
  symbol : Nat
  addend : Int
  /-- The symbol to subtract, for a distance between two labels. -/
  less : Option Nat := none
  /-- The instruction that the value is relative to, if it is not the one
  at `offset`. -/
  base : Option Nat := none
  deriving Inhabited, DecidableEq, Repr

structure Contribution where
  index : Nat
  name : String
  kind : Nat
  flags : Nat
  align : Nat
  size : Nat
  stride : Nat
  link : Nat
  /-- `size` bytes. Empty for NOBITS storage, and for sections which are neither loaded nor `studied`. -/
  data : ByteArray
  relocs : Array Reloc
  deriving Inhabited

def Contribution.alloc (s : Contribution) := s.flags &&& 2 != 0
def Contribution.writes (s : Contribution) := s.flags &&& 1 != 0
def Contribution.code (s : Contribution) := s.flags &&& 4 != 0
def Contribution.tls (s : Contribution) := s.flags &&& 0x400 != 0
def Contribution.zero (s : Contribution) := s.kind == 8

inductive Location where
  | undefined
  | absolute
  | common
  | inside (index : Nat)
  deriving DecidableEq, Repr, Inhabited

structure InputSymbol where
  name : String
  binding : Nat
  kind : Nat
  visibility : Nat
  location : Location
  value : Nat
  size : Nat
  /-- The bits of st_other that belong to the machine. -/
  other : Nat := 0
  deriving Inhabited, Repr

structure Comdat where
  signature : String
  members : List Nat
  deriving Inhabited

/-- Bytes `start` to `stop` of a section go away. -/
structure Cut where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

/-- The new position of an old one. -/
def shift (cuts : List Cut) (p : Nat) : Nat :=
  p - cuts.foldl (fun n c => n + (min p c.stop - min p c.start)) 0

structure ObjectFile where
  path : String
  machine : Machine
  /-- e_flags -/
  flags : Nat
  sections : Array Contribution
  symbols : Array InputSymbol
  /-- Groups with GRP_COMDAT compete by signature. A section that describes a member counts as one. -/
  comdats : List Comdat
  /-- Every SHT_GROUP is kept or collected as a unit. -/
  groups : List (List Nat)
  /-- The bits of the property that all inputs have to share, zero when
  absent. -/
  features : Nat
  /-- Its other GNU properties, such as a stack request. -/
  markers : LinkProperty.Rows
  execStack : Bool
  /-- The whole file, for the parts of the output which are not loaded. -/
  bytes : ByteArray
  /-- Bytes that `SystemLinkTidy` removed from each section. -/
  cuts : Array (List Cut)
  /-- Whether it is from an archive that --exclude-libs names. Other modules don't see the names that it defines. -/
  withheld : Bool := false
  deriving Inhabited

def propertyName := ".note.gnu.property"

/-- The bits of the feature property in the properties from `q` to `stop`, each padded to `w` bytes. -/
def featureProperties (number : Nat → Nat) (w property stop : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, q =>
    if q+8 > stop then 0 else
      let len := number (q+4)
      (if number q == property && len == 4 then number (q+8) else 0) ||| featureProperties number w property stop fuel (q+8+(len+w-1)/w*w)

/-- Those of all notes from `p` to `stop`. A section can hold several, as after `ld -r`, and the file has the bits of each. -/
def featureNotes (number : Nat → Nat) (w property stop : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, p =>
    if p+16 > stop then 0 else
      let names := number p
      let desc := number (p+4)
      -- Name and descriptor are padded as the section is aligned.
      let body := p+(12+names+w-1)/w*w
      (if number (p+8) == 5 && names == 4 && number (p+12) == 0x00554e47 then
        featureProperties number w property (body+desc) (desc/8+1) body else 0) |||
      featureNotes number w property stop fuel (body+(desc+w-1)/w*w)

/-- Read the feature bits of a section. Properties are padded to the size of an address. -/
def featureBits (m : Machine) (b : ByteArray) (property start size : Nat) : Nat :=
  featureNotes (m.read b · 4) m.word property (start+size) (size/8+1) start

/-- The relocation tables of each section. -/
def relocTables (f : FileInfo) : Std.HashMap Nat (Array Section) :=
  f.sections.foldl (init := {}) fun m t =>
    if t.relocations then m.alter t.info fun ts => some ((ts.getD #[]).push t) else m

/-- A record of a compact table, which Clang writes with `--crel`. -/
def Reloc.ofCrel (x : LinkCrel.Record) : Reloc := {offset := x.offset, code := x.code, symbol := x.symbol, addend := CoreLink.signed 8 x.addend}

/-- Read a compact table. -/
def readCrel (m : Machine) (b : ByteArray) (f : FileInfo) (t : Section) : Result (List Reloc) := do
  require (m == .x86 && t.link == f.table) "unsupported compact relocations"
  let table ← LinkCrel.decode (b.extract t.start (t.start+t.size))
  require table.hasAddends "unsupported compact relocations without addends"
  table.rows.mapM fun x => do
    require (x.symbol < f.symbols.size || x.code == 0) "invalid relocation symbol"
    return .ofCrel x

def readRelocs (m : Machine) (b : ByteArray) (f : FileInfo) (tables : Array Section) (s : Section) : Result (Array Reloc) := do
  let form := m.format
  let mut out := #[]
  let row := m.relocation
  for t in tables do
    if t.kind == crelKind then
      out := out ++ ((← readCrel m b f t).filter (·.code != 0)).toArray
      continue
    require (t.kind == (if m.inPlace then 9 else 4) && t.stride == row && t.size % row == 0 && t.link == f.table)
      s!"expected {if m.inPlace then "REL" else "RELA"} relocations"
    for i in [:t.size/row] do
      let p := t.start+row*i
      let offset := form.address b p
      let (symbol,code) := form.info (form.address b (p+form.word))
      let code := if m == .sparc then Sparc.canonical code else code
      let own := if m.inPlace then 0 else form.signed (form.address b (p+2*form.word))
      let addend ← if !(m.inPlace || m == .sh && Sh.held code) then pure own else
        match m.rule code with
        | none => pure 0
        | some rule =>
          require (offset+rule.width ≤ s.size && s.kind != 8) "relocation outside its section"
          pure (own + m.implicit code rule (m.read b (s.start+offset) rule.width))
      let r : Reloc := {offset, code, symbol, addend}
      require (r.symbol < f.symbols.size || r.code == 0) "invalid relocation symbol"
      if r.code != 0 then out := out.push r
  return out

/-- Whether a comparison reads the section although no loader does. Its bytes are kept too: rustc's metadata, and
the compiler's list of symbols whose address matters, `SHT_LLVM_ADDRSIG`. -/
def studied (name : String) (kind : Nat) : Bool := name == ".rustc" || kind == 0x6fff4c03

def readSection (m : Machine) (b : ByteArray) (f : FileInfo) (tables : Std.HashMap Nat (Array Section)) (names s : Section) : Result Contribution := do
  let f' := m.format
  let head := f'.sections b + f'.section_*s.index
  let name := ofLetters (← nameAt b names (m.read b head 4))
  let align := max 1 (f'.sectionAlign b head)
  require (2^align.log2 == align && align ≤ 2^30) s!"invalid alignment of {name}"
  require (s.flags &&& 0x800 == 0 || s.flags &&& 2 == 0) s!"compressed section {name} is allocated"
  let live := s.flags &&& 2 != 0 && s.flags &&& 0x80000000 == 0
  require (!live || s.kind != 9) "unexpected allocated relocation table"
  let data := if (live || studied name s.kind) && s.kind != 8 then b.extract s.start (s.start+s.size) else .empty
  -- GNU ld keeps what notes refer to, even those that no loader reads.
  let relocs ← if live || s.kind == 7 then readRelocs m b f (tables.getD s.index #[]) s else pure #[]
  require (s.kind != 8 || relocs.isEmpty) s!"relocation in zero-filled section {name}"
  return ⟨s.index,name,s.kind,if live then s.flags else s.flags ^^^ (s.flags &&& 2),align,s.size,s.stride,s.link,data,relocs⟩

-- Compiled code parses a literal this large at each use, and a constant once.
@[noinline] private def absolute : Nat := 0x10000fff1
@[noinline] private def common : Nat := 0x10000fff2
@[noinline] private def largeCommon : Nat := 0x10000ff02
private def location (raw : Nat) : Location :=
  if raw == 0 then .undefined
  else if raw == absolute then .absolute
  else if raw == common || raw == largeCommon then .common
  else .inside raw

private def readSymbol' (m : Machine) (sections : Array Contribution) (i : Nat) (s : Symbol) : Result InputSymbol := do
  let name := ofLetters s.name
  -- SPARC notes which global registers the code uses as symbols without a value.
  if m == .sparc && s.kind == 13 then return ⟨"",0,0,0,.absolute,0,0,0⟩
  let place := if i == 0 then .undefined else location s.sect
  require ([0,1,2,10].contains s.binding) s!"unsupported binding of {name}"
  require (s.kind ≤ 6 || s.kind == 10) s!"unsupported type of {name}"
  require (i == 0 || s.binding == 0 || !name.isEmpty) "unnamed global symbol"
  if let .inside k := place then
    require (k < sections.size) s!"invalid section of {name}"
  if place == .common then
    require (s.value > 0 && 2^s.value.log2 == s.value && s.kind != 6) s!"invalid common symbol {name}"
  -- A section symbol takes the place of its section.
  return ⟨name,s.binding,s.kind,s.other%4,place,s.value,s.size,s.other/4*4⟩

/-- Sections with SHF_LINK_ORDER: their numbers, and those of the sections that they describe. -/
def linkedSections (sections : List Section) : List (Nat × Nat) :=
  sections.zipIdx.filterMap fun (s,i) => if s.flags &&& 0x80 != 0 then some (i,s.link) else none

/-- Add the sections that describe one of these, until there are no more. One can come before the section that it describes. -/
def spread (links : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, members => members
  | fuel+1, members =>
    let more := links.foldl (fun ms (i,owner) => if ms.contains owner && !ms.contains i then ms++[i] else ms) members
    if more.length == members.length then members else spread links fuel more

/-- A section that describes a member of a group goes with it. LLD refuses the link instead, and GNU ld exports a
definition in such a section with a meaningless address, or refuses a reference to it. -/
def follow (links : List (Nat × Nat)) (members : List Nat) : List Nat := spread links links.length members

/-- Read an object. The path is added later. -/
def ObjectFile.decode (b : ByteArray) : Result ObjectFile := do
  let some machine := Machine.ofFile b | throw "unsupported ELF machine"
  let number := machine.read
  let f ← machine.format.readInfo 1 machine.code b
  let some names := f.sections[machine.format.sectionNames b]? | throw "missing section names"
  require (names.kind == 3) "expected section name table"
  let sections ← f.sections.mapM (readSection machine b f (relocTables f) names)
  let symbols ← (Array.range f.symbols.size).mapM fun i => readSymbol' machine sections i f.symbols[i]!
  if sections.any (·.name.startsWith ".gnu.lto_") then
    -- A fat object also has ordinary code. Only slim ones need the compiler.
    require (!symbols.any fun s => s.name == "__gnu_lto_slim") "LTO input needs compiling first"
  let mut comdats : List Comdat := []
  let mut groups := []
  for s in f.sections do
    if s.kind != 17 then continue
    require (s.size ≥ 4 && s.size % 4 == 0 && s.link == f.table) "invalid section group"
    let word := number b s.start 4
    require (word ≤ 1) "unsupported section group flags"
    let members := (List.range (s.size/4-1)).map fun j => number b (s.start+4+4*j) 4
    require (members.all (· < sections.size)) "invalid section group member"
    groups := members :: groups
    let some sym := symbols[s.info]? | throw "invalid section group signature"
    -- An assembler can sign a group with the symbol of a section. No other symbol stands for a name.
    let signature := match sym.location with
      | .inside k => if sym.name.isEmpty && sym.kind == 3 then sections[k]!.name else sym.name
      | _ => sym.name
    require (!signature.isEmpty) "unnamed section group"
    if word == 1 then comdats := ⟨signature,members⟩ :: comdats
  let features := (sections.toList.zip f.sections.toList).foldl (init := 0) fun n (s,raw) =>
    if s.kind == 7 && s.alloc && s.name == propertyName then
      n ||| (machine.property.elim 0 fun p => featureBits machine b p raw.start raw.size) else n
  -- A linker ignores properties that it does not know.
  let markers := if machine.word != 8 then [] else (sections.toList.zip f.sections.toList).foldl (init := []) fun rows (s,raw) =>
    if s.kind == 7 && s.alloc && s.name == propertyName then
      ((LinkProperty.decodeAll b raw.start raw.size machine.code).toOption.elim rows LinkProperty.join).filter
        (!LinkProperty.featureKinds.contains ·.1) else rows
  let execStack := match sections.find? (·.name == ".note.GNU-stack") with
    | some s => s.code
    | none => false
  let links := linkedSections f.sections.toList
  let competing := comdats.reverse.map fun g => {g with members := follow links g.members}
  return ⟨"",machine,machine.format.flags b,sections,symbols,competing,groups,features,markers,execStack,b,#[],false⟩

def ObjectFile.read (path : String) (b : ByteArray) : Result ObjectFile :=
  label path ((decode b).map fun f => {f with path, bytes := b})

/-- A definition or reference in the dynamic symbol table of a library. -/
structure SharedSymbol where
  name : String
  /-- The name of the version, if it has one. -/
  version : Option String
  /-- Only a reference naming this version can use the definition. -/
  hidden : Bool
  binding : Nat
  kind : Nat
  visibility : Nat
  defined : Bool
  absolute : Bool
  value : Nat
  size : Nat
  /-- The file has no bytes for it, only zeros in memory. -/
  zeros : Bool := false
  /-- The alignment that its address and section give it, a power of two. -/
  align : Nat := 1
  /-- For LLD mode: COMMON storage of the program gives way to it, as in Bald. -/
  takes : Bool := false
  deriving Inhabited, Repr, DecidableEq

/-- The name that an undefined symbol asks for. One with a version only wants that version. -/
def SharedSymbol.wanted (s : SharedSymbol) : String :=
  match s.version with
  | some v => s.name ++ "@" ++ v
  | none => s.name

structure SharedFile where
  path : String
  machine : Machine
  soname : String
  needed : List String
  symbols : Array SharedSymbol
  /-- The versions that the library defines. -/
  versions : List String
  /-- Address ranges which are read-only once relocated. -/
  readonly : List (Nat × Nat)
  /-- Where the loader looks for the needed libraries, with entries separated by colons. -/
  runpath : Option String
  /-- Its place among the inputs of the command. -/
  place : Nat := 0
  /-- The command only wants it if something uses it. -/
  optional : Bool := false
  /-- The libraries in front of it in the command: the SONAME of each, and those that it needs. -/
  before : List (String × List String) := []
  deriving Inhabited

/-- Whether GNU ld expects the loader to find this library because of others: a library of the link names it in DT_NEEDED, or one in front of it
does that is left out, but that the loader finds in the same way. -/
def SharedFile.named (kept : List SharedFile) (lib : SharedFile) : Bool :=
  let found := lib.before.foldl (init := []) fun names (soname,needed) =>
    if kept.any (·.soname == soname) || names.contains soname then names ++ needed else names
  kept.any (·.needed.contains lib.soname) || found.contains lib.soname

/-- The order of the libraries does not matter. -/
theorem SharedFile.named_perm {a b : List SharedFile} (h : a.Perm b) (lib : SharedFile) : lib.named a = lib.named b := by
  unfold named
  simp only [h.any_eq]

def nameText (b : ByteArray) (table : Section) (at_ : Nat) : Result String := do
  return ofLetters (← nameAt b table at_)

/-- Follow a chain of at most this many Verdef records from `p` on, and put the index and first name of each in front of `out`. -/
def versionDefsFrom (number : ByteArray → Nat → Nat → Nat) (b : ByteArray) (strings : Section) (stop : Nat) :
    Nat → Nat → List (Nat × String) → Result (List (Nat × String))
  | 0, _, out => return out
  | count+1, p, out => do
    require (p+20 ≤ stop) "invalid version definitions"
    let aux := p + number b (p+12) 4
    require (aux+8 ≤ stop) "invalid version definitions"
    let out := (number b (p+4) 2 % 0x8000,← nameText b strings (number b aux 4)) :: out
    -- The last record ends the chain, whatever the count says.
    if number b (p+16) 4 == 0 then return out else versionDefsFrom number b strings stop count (p + number b (p+16) 4) out

def versionDefs (number : ByteArray → Nat → Nat → Nat) (b : ByteArray) (strings s : Section) : Result (List (Nat × String)) :=
  versionDefsFrom number b strings (s.start+s.size) s.info s.start []

/-- The same for the Vernaux records of one library. -/
def versionAsksFrom (number : ByteArray → Nat → Nat → Nat) (b : ByteArray) (strings : Section) (stop : Nat) :
    Nat → Nat → List (Nat × String) → Result (List (Nat × String))
  | 0, _, out => return out
  | count+1, q, out => do
    require (q+16 ≤ stop) "invalid version requirements"
    let out := (number b (q+6) 2 % 0x8000,← nameText b strings (number b (q+8) 4)) :: out
    if number b (q+12) 4 == 0 then return out else versionAsksFrom number b strings stop count (q + number b (q+12) 4) out

/-- The same for all Verneed records, one for each library. -/
def versionNeedsFrom (number : ByteArray → Nat → Nat → Nat) (b : ByteArray) (strings : Section) (stop : Nat) :
    Nat → Nat → List (Nat × String) → Result (List (Nat × String))
  | 0, _, out => return out
  | count+1, p, out => do
    require (p+16 ≤ stop) "invalid version requirements"
    let out ← versionAsksFrom number b strings stop (number b (p+2) 2) (p + number b (p+8) 4) out
    if number b (p+12) 4 == 0 then return out else versionNeedsFrom number b strings stop count (p + number b (p+12) 4) out

def versionNeeds (number : ByteArray → Nat → Nat → Nat) (b : ByteArray) (strings s : Section) : Result (List (Nat × String)) :=
  versionNeedsFrom number b strings (s.start+s.size) s.info s.start []

/-- The dynamic tags and their values, up to DT_NULL. -/
def SharedFile.tags (m : Machine) (b : ByteArray) (dyn : Section) : List (Nat × Nat) :=
  let w := m.word
  ((List.range (dyn.size/(2*w))).map fun i => (m.read b (dyn.start+2*w*i) w,m.read b (dyn.start+2*w*i+w) w)).takeWhile (·.1 != 0)

/-- The SONAME, the needed libraries and the search path for them. `name` is recorded for a library without
a SONAME, or with an empty one. DT_RUNPATH takes the place of DT_RPATH. -/
def SharedFile.identity (m : Machine) (name : String) (b : ByteArray) (f : FileInfo) : Result (String × List String × Option String) := do
  let some dyn := f.sections.toList.find? (·.kind == 6) | throw "missing dynamic section"
  let some strings := f.sections[dyn.link]? | throw "missing dynamic strings"
  require (dyn.start+dyn.size ≤ b.size) "truncated dynamic section"
  let tags := tags m b dyn
  require (tags.all fun t => t.1 != 0x6ffffffb || t.2 &&& 0x08000000 == 0) "expected a shared library, found an executable"
  let needed ← (tags.filter (·.1 == 1)).mapM fun t => nameText b strings t.2
  let path ← ((tags.find? (·.1 == 29)) <|> tags.find? (·.1 == 15)).mapM fun t => nameText b strings t.2
  let own ← match (tags.filter (·.1 == 14)).getLast? with
    | some t => nameText b strings t.2
    | none => .ok ""
  return (if own.isEmpty then name else own,needed,path)

/-- Symbol `i` with its version, or none if it is no symbol of the program. `versions` is the table of version indexes. -/
def SharedFile.symbolAt (machine : Machine) (b : ByteArray) (f : FileInfo) (defs needs : List (Nat × String)) (versions : Option Section)
    (i : Nat) : Result (Option SharedSymbol) := do
  let s := f.symbols[i]!
  if s.binding == 0 || machine == .sparc && s.kind == 13 then return none
  let raw := (versions.map fun v => machine.read b (v.start+2*i) 2).getD 1
  let idx := raw % 0x8000
  let defined := s.sect != 0
  -- GNU ld can list `__start_x` of a library as hidden. The loader passes over such a definition.
  if defined && (s.other%4 == 1 || s.other%4 == 2) then return none
  -- Index zero is local and index one has no version.
  if defined && idx == 0 then return none
  let version := if idx ≤ 1 then none else (if defined then defs else needs).lookup idx
  require (idx ≤ 1 || version.isSome || !defined) s!"unknown version of {ofLetters s.name}"
  -- The definition of a version is not a symbol of the program.
  if defined && s.sect == 0xfff1 && s.kind == 1 && s.size == 0 && version == some (ofLetters s.name) then return none
  -- A section with alignment 0 asks for none.
  let own := if s.sect < f.sections.size then max 1 (machine.format.sectionAlign b (machine.format.sections b + machine.format.section_*s.sect)) else 1
  return some ⟨ofLetters s.name,version,raw ≥ 0x8000,s.binding,s.kind,s.other%4,
    defined,s.sect == 0xfff1,s.value,s.size,s.sect == 0xfff2 || s.size != 0 && f.sections[s.sect]?.any (·.kind == 8),
    Nat.gcd (Nat.gcd s.value own) (2^30),false⟩

/-- The symbols with their versions, and the versions that the library defines. -/
def SharedFile.contents (machine : Machine) (b : ByteArray) (f : FileInfo) : Result (Array SharedSymbol × List String) := do
  let number := machine.read
  let find := fun kind => f.sections.toList.find? (·.kind == kind)
  let some dyn := find 6 | throw "missing dynamic section"
  let some strings := f.sections[dyn.link]? | throw "missing dynamic strings"
  let defs ← (find 0x6ffffffd).elim (pure []) (versionDefs number b strings)
  let needs ← (find 0x6ffffffe).elim (pure []) (versionNeeds number b strings)
  let versions := find 0x6fffffff
  require (versions.all fun v => v.size == 2*f.symbols.size && v.start+v.size ≤ b.size) "invalid symbol versions"
  let symbols ← (List.range f.symbols.size).tail.filterMapM (symbolAt machine b f defs needs versions)
  return (symbols.toArray,defs.map (·.2))

/-- What the loader protects, from the program headers. -/
def SharedFile.protected_ (machine : Machine) (b : ByteArray) : List (Nat × Nat) :=
  let (base,count) := machine.format.programs b
  (((List.range count).map fun i => machine.format.readProgram b (base+machine.format.program*i)).filter fun h =>
    h.kind == 0x6474e552 || (h.kind == 1 && h.flags &&& 2 == 0)).map fun h => (h.addr,h.addr+h.memsz)

def SharedFile.read (path name : String) (b : ByteArray) : Result SharedFile := label path do
  let some machine := Machine.ofFile b | throw "unsupported ELF machine"
  let f ← machine.format.readInfo 3 machine.code b 11
  let (soname,needed,runpath) ← identity machine name b f
  let (symbols,versions) ← contents machine b f
  return ⟨path,machine,soname,needed,symbols,versions,protected_ machine b,runpath,0,false,[]⟩

def isElf (b : ByteArray) : Bool := Relr.Elf.number b 0 4 == 0x464c457f

end SystemLink
