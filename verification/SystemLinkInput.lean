import SystemLinkOptions
import RelrObjects
import RelrNumber
import LinkReferenceThin

/-! Relocatable objects and shared libraries as the linker sees them.
Section names, types and flags are kept as found, without a list of
expected families. Names are byte strings: each byte becomes the
character with that code, so every ELF spelling has its own String. -/
namespace SystemLink
open Relr.Elf Relr.Elf.Objects

deriving instance Inhabited for Relr.Elf.Objects.Symbol

def spell (name : List Nat) : String := String.ofList (name.map Char.ofNat)
def letters (s : String) : List Nat := s.toList.map Char.toNat

structure Reloc where
  offset : Nat
  code : Nat
  /-- Index into the symbol table of the object. -/
  symbol : Nat
  addend : Int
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
  /-- Empty for NOBITS storage, otherwise `size` bytes. -/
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
  deriving Inhabited, Repr

structure Comdat where
  signature : String
  members : List Nat
  deriving Inhabited

structure ObjectFile where
  path : String
  sections : Array Contribution
  symbols : Array InputSymbol
  /-- Groups with GRP_COMDAT compete by signature. -/
  comdats : List Comdat
  /-- Every SHT_GROUP is kept or collected as a unit. -/
  groups : List (List Nat)
  /-- The bits of GNU_PROPERTY_X86_FEATURE_1_AND, zero when absent. -/
  features : Nat
  execStack : Bool
  deriving Inhabited

private def label (path : String) (r : Except String α) : Result α :=
  r.mapError fun e => s!"{path}: {e}"

def propertyName := ".note.gnu.property"

/-- Read the x86 feature word. Properties are padded to eight bytes. -/
private def featureBits (b : ByteArray) (start size : Nat) : Nat := Id.run do
  let mut p := start
  let stop := start+size
  -- A section can hold several notes, as after `ld -r`.
  for _ in [:size/16+1] do
    if p+16 > stop then return 0
    let names := number b p 4
    let desc := number b (p+4) 4
    let body := p+12+(names+3)/4*4
    if number b (p+8) 4 == 5 && names == 4 && number b (p+12) 4 == 0x00554e47 then
      let mut q := body
      for _ in [:desc/8+1] do
        if q+8 > body+desc then break
        let len := number b (q+4) 4
        if number b q 4 == 0xc0000002 && len == 4 then return number b (q+8) 4
        q := q+8+(len+7)/8*8
    p := body+(desc+7)/8*8
  return 0

private def readRelocs (b : ByteArray) (f : FileInfo) (s : Section) : Result (Array Reloc) := do
  let mut out := #[]
  for t in f.sections do
    if t.info != s.index || !t.relocations then continue
    require (t.kind == 4 && t.stride == 24 && t.size % 24 == 0 && t.link == f.table)
      "expected RELA relocations"
    for i in [:t.size/24] do
      let p := t.start+24*i
      let raw := number b (p+16) 8
      let r : Reloc := ⟨number b p 8,number b (p+8) 4,number b (p+12) 4,
        if raw < 2^63 then (raw : Int) else (raw : Int)-2^64⟩
      require (r.symbol < f.symbols.size || r.code == 0) "invalid relocation symbol"
      if r.code != 0 then out := out.push r
  return out

/-- Contents that no program loads but other tools read, such as rustc's
crate metadata and tracing probes. Debug information is left out. -/
def unloaded (name : String) (kind flags : Nat) : Bool :=
  flags &&& 2 == 0 && flags &&& 0x80000000 == 0 && (kind == 1 || kind == 7) &&
    ![".debug",".zdebug",".gdb_index",".stab",".note.GNU-stack",".gnu.lto_",".gnu_debug"].any fun p => name.startsWith p

private def readSection (b : ByteArray) (f : FileInfo) (names s : Section) : Result Contribution := do
  let head := number b 40 8 + 64*s.index
  let name := spell (← nameAt b names (number b head 4))
  let align := max 1 (number b (head+48) 8)
  require (2^align.log2 == align && align ≤ 2^30) s!"invalid alignment of {name}"
  require (s.flags &&& 0x800 == 0 || s.flags &&& 2 == 0) s!"compressed section {name} is allocated"
  let live := s.flags &&& 2 != 0 && s.flags &&& 0x80000000 == 0
  require (!live || s.kind != 9) "unexpected allocated relocation table"
  let live := live || unloaded name s.kind s.flags
  require (!live || s.flags &&& 0x800 == 0) s!"compressed section {name}"
  let data := if live && s.kind != 8 then b.extract s.start (s.start+s.size) else .empty
  let relocs ← if live then readRelocs b f s else pure #[]
  require (s.kind != 8 || relocs.isEmpty) s!"relocation in zero-filled section {name}"
  return ⟨s.index,name,s.kind,if live then s.flags else s.flags ^^^ (s.flags &&& 2),align,s.size,s.stride,s.link,data,relocs⟩

private def location (raw : Nat) : Location :=
  if raw == 0 then .undefined
  else if raw == 0x10000fff1 then .absolute
  else if raw == 0x10000fff2 || raw == 0x10000ff02 then .common
  else .inside raw

private def readSymbol' (sections : Array Contribution) (i : Nat) (s : Symbol) : Result InputSymbol := do
  let name := spell s.name
  let place := if i == 0 then .undefined else location s.sect
  require ([0,1,2,10].contains s.binding) s!"unsupported binding of {name}"
  require (s.kind ≤ 6 || s.kind == 10) s!"unsupported type of {name}"
  require (i == 0 || s.binding == 0 || !name.isEmpty) "unnamed global symbol"
  if let .inside k := place then
    require (k < sections.size) s!"invalid section of {name}"
  if place == .common then
    require (s.value > 0 && 2^s.value.log2 == s.value && s.kind != 6) s!"invalid common symbol {name}"
  -- A section symbol takes the place of its section.
  return ⟨name,s.binding,s.kind,s.other%4,place,s.value,s.size⟩

def ObjectFile.read (path : String) (b : ByteArray) : Result ObjectFile := label path do
  let f ← readInfoAs 8 1 b
  let some names := f.sections[sectionNames b]? | throw "missing section names"
  let sections ← f.sections.mapM (readSection b f names)
  let symbols ← (Array.range f.symbols.size).mapM fun i => readSymbol' sections i f.symbols[i]!
  if sections.any (·.name.startsWith ".gnu.lto_") then
    -- A fat object also has ordinary code. Only slim ones need the compiler.
    require (!symbols.any fun s => s.name == "__gnu_lto_slim") "LTO input needs compiling first"
  let mut comdats := []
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
    -- An assembler can sign a group with the symbol of a section.
    let signature := match sym.location with
      | .inside k => if sym.name.isEmpty then sections[k]!.name else sym.name
      | _ => sym.name
    require (!signature.isEmpty) "unnamed section group"
    if word == 1 then comdats := ⟨signature,members⟩ :: comdats
  let features := (sections.toList.zip f.sections.toList).foldl (init := 0) fun n (s,raw) =>
    if s.kind == 7 && s.alloc && s.name == propertyName then n ||| featureBits b raw.start raw.size else n
  let execStack := match sections.find? (·.name == ".note.GNU-stack") with
    | some s => s.code
    | none => false
  return ⟨path,sections,symbols,comdats.reverse,groups,features,execStack⟩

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
  deriving Inhabited, Repr, DecidableEq

structure SharedFile where
  path : String
  soname : String
  needed : List String
  symbols : Array SharedSymbol
  /-- The versions that the library defines. -/
  versions : List String
  /-- Address ranges which are read-only once relocated. -/
  readonly : List (Nat × Nat)
  deriving Inhabited

private def text (b : ByteArray) (table : Section) (at_ : Nat) : Result String := do
  return spell (← nameAt b table at_)

/-- Follow a chain of Verdef records and keep each index and first name. -/
private def versionDefs (b : ByteArray) (strings s : Section) : Result (List (Nat × String)) := do
  let mut out := []
  let mut p := s.start
  for _ in [:s.info] do
    require (p+20 ≤ s.start+s.size) "invalid version definitions"
    let aux := p + number b (p+12) 4
    require (aux+8 ≤ s.start+s.size) "invalid version definitions"
    out := (number b (p+4) 2 % 0x8000,← text b strings (number b aux 4)) :: out
    p := p + number b (p+16) 4
  return out

private def versionNeeds (b : ByteArray) (strings s : Section) : Result (List (Nat × String)) := do
  let mut out := []
  let mut p := s.start
  for _ in [:s.info] do
    require (p+16 ≤ s.start+s.size) "invalid version requirements"
    let mut q := p + number b (p+8) 4
    for _ in [:number b (p+2) 2] do
      require (q+16 ≤ s.start+s.size) "invalid version requirements"
      out := (number b (q+6) 2 % 0x8000,← text b strings (number b (q+8) 4)) :: out
      q := q + number b (q+12) 4
    p := p + number b (p+12) 4
  return out

/-- `name` is recorded for a library without a SONAME. -/
def SharedFile.read (path name : String) (b : ByteArray) : Result SharedFile := label path do
  let f ← readInfoFor 8 3 62 b 11
  let find := fun kind => f.sections.toList.find? (·.kind == kind)
  let some dyn := find 6 | throw "missing dynamic section"
  let some strings := f.sections[dyn.link]? | throw "missing dynamic strings"
  let mut soname := none
  let mut needed := []
  for i in [:dyn.size/16] do
    let p := dyn.start+16*i
    let value := number b (p+8) 8
    match number b p 8 with
    | 0 => break
    | 1 => needed := (← text b strings value) :: needed
    | 14 => soname := some (← text b strings value)
    | 0x6ffffffb => require (value &&& 0x08000000 == 0) "expected a shared library, found an executable"
    | _ => pure ()
  let defs ← match find 0x6ffffffd with
    | some s => versionDefs b strings s
    | none => pure []
  let needs ← match find 0x6ffffffe with
    | some s => versionNeeds b strings s
    | none => pure []
  let versions := find 0x6fffffff
  if let some v := versions then
    require (v.size == 2*f.symbols.size && v.start+v.size ≤ b.size) "invalid symbol versions"
  let mut symbols := #[]
  for i in [1:f.symbols.size] do
    let s := f.symbols[i]!
    if s.binding == 0 then continue
    let raw := (versions.map fun v => number b (v.start+2*i) 2).getD 1
    let idx := raw % 0x8000
    let defined := s.sect != 0
    -- Index zero is local and index one has no version.
    if defined && idx == 0 then continue
    let version := if idx ≤ 1 then none else (if defined then defs else needs).lookup idx
    require (idx ≤ 1 || version.isSome || !defined) s!"unknown version of {spell s.name}"
    -- The definition of a version is not a symbol of the program.
    if defined && s.sect == 0xfff1 && s.kind == 1 && s.size == 0 && version == some (spell s.name) then continue
    symbols := symbols.push ⟨spell s.name,version,raw ≥ 0x8000,s.binding,s.kind,s.other%4,
      defined,s.sect == 0xfff1,s.value,s.size⟩
  let base := number b 32 8
  let mut readonly := []
  for i in [:number b 56 2] do
    let p := base+56*i
    let kind := number b p 4
    if kind == 0x6474e552 || (kind == 1 && number b (p+4) 4 &&& 2 == 0) then
      let start := number b (p+16) 8
      readonly := (start,start+number b (p+40) 8) :: readonly
  return ⟨path,soname.getD name,needed.reverse,symbols,defs.map (·.2),readonly⟩

/-- The members of an archive in file order. A thin archive gives
the path of each member instead of its bytes. -/
inductive Member where
  | bytes (name : String) (data : ByteArray)
  | external (path : String)

def isElf (b : ByteArray) : Bool := number b 0 4 == 0x464c457f

private def decimal (b : ByteArray) (p n : Nat) : Result Nat := do
  let word := (spell ((List.range n).map fun i => bytes b (p+i))).trimAscii.toString
  let some n := word.toNat? | throw "invalid archive header"
  return n

private def upTo (b : ByteArray) (p stop : Nat) (last : Nat) : String := Id.run do
  let mut out := ""
  for i in [p:stop] do
    let c := bytes b i
    if c == last then break
    out := out.push (Char.ofNat c)
  return out

def archive (path : String) (b : ByteArray) : Result (Array Member) := label path do
  if LinkReference.Bsd.recognizes b then
    let d ← LinkReference.Bsd.directory b true
    return ((← LinkReference.Bsd.rows b d).map fun h =>
      .bytes (spell (h.label.data.toList.map UInt8.toNat)) h.data).toArray
  let thin := LinkReference.Thin.magic b
  let mut long : Option (Nat × Nat) := none
  let mut out := #[]
  let mut p := 8
  while p < b.size do
    require (p+60 ≤ b.size && number b (p+58) 2 == 0x0a60) "invalid archive header"
    let size ← decimal b (p+48) 10
    let start := p+60
    let raw := (spell ((List.range 16).map fun i => bytes b (p+i))).trimAsciiEnd.toString
    let special := raw == "/" || raw == "//" || raw == "/SYM64/"
    let inside := special || !thin
    require (!inside || start+size ≤ b.size) "truncated archive member"
    if raw == "//" then long := some (start,start+size)
    if !special then
      let name ← match raw.dropPrefix? "/" with
        | some digits =>
          let some (first,stop) := long | throw "missing long archive names"
          let some off := digits.toString.toNat? | throw "invalid long archive name"
          let text := upTo b (first+off) stop 10
          pure (text.dropSuffix "/").toString
        | none => pure (raw.dropSuffix "/").toString
      out := out.push (if thin then .external name else .bytes name (b.extract start (start+size)))
    p := start + if inside then size+size%2 else 0
  return out

end SystemLink
