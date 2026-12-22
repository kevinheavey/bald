import LinkReferenceDynamicFixups
import LinkReferenceDynamicProperties
import LinkReferenceDynamicSymbolic

/-! Dynamic links start at ELF snapshots. Keep the original symbol rows
and input section offsets until the output addresses are known. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Elf.Objects

structure Direct where
  source : String
  offset : Nat
  label : String
  value : Nat
  addend : Int
  branch : Bool

def Direct.field (r : Direct) (m : Map) : LinkLayout.Field :=
  let p := addr m r.source+r.offset
  ⟨if r.branch then .plt32 else .pc32,p,p,addr m r.label+r.value,r.addend⟩

structure CopySlot where
  source : Import
  offset : Nat
  size : Nat
  align : Nat
  info : Nat
  aliases : List Import

/-- A local indirect function is never a plain address fixup. Each
slot records the code offset of its resolver, even in RELR mode. -/
structure ResolverSlot where
  source : String
  offset : Nat
  resolver : Nat
  deriving DecidableEq

def ResolverSlot.site (x : ResolverSlot) (m : Map) := addr m x.source + x.offset
def ResolverSlot.pc (x : ResolverSlot) (m : Map) := addr m ".text" + x.resolver

structure ResolverAccess where
  field : Nat
  operand : GotOperand
  slot : ResolverSlot

structure Resolvers where
  slots : List ResolverSlot := []
  accesses : List ResolverAccess := []
  calls : List (Nat × Nat) := []

/-- The entry and ordered call displacement fields of a DT_INIT or
DT_FINI routine. All offsets are relative to the packed text. -/
structure Routine where
  entry : Nat
  fields : List Nat

structure Job where
  soname : Name
  pieces : List Piece
  exports : List Export
  imports : List Import := []
  weakImports : List Import := []
  pointers : List Reference := []
  calls : List Reference := []
  startup : Option (Name × Nat) := none
  libraries : List Relr.Dynamic.Source := []
  needed : List Name := []
  ranges : List LinkObjects.Unwind.Span := []
  now : Bool := false
  output : OutputOptions := {}
  binding : LocalBinding := .ordinary
  -- The raw path string for the selected dynamic tag.
  runpath : Option Name := none
  fixups : Fixups := ⟨[],[],[]⟩
  direct : List Direct := []
  nodes : List VersionNode := []
  copies : List CopySlot := []
  privateNames : List Name := []
  resolvers : Resolvers := {}
  indirectDependencies : Bool := false
  properties : LinkProperty.Rows := []
  routines : List (Nat × Routine) := []
  -- Input bytes and the optional C startup prefix, excluding alignment gaps.
  textRanges : List (Nat × Nat) := []

def Job.ibt (j : Job) := ((j.properties.lookup LinkProperty.feature1).getD 0).testBit 0

/-- Whether an indirect function can choose an address at load time. -/
def Job.indirect (j : Job) :=
  !j.resolvers.slots.isEmpty || j.indirectDependencies || j.exports.any (·.kind == 10)

def Job.extended (j : Job) := !j.copies.isEmpty || j.indirect

def Job.indirectRows (j : Job) (m : Map) : List Rela := j.resolvers.slots.map fun x =>
  ⟨x.source,x.offset,37,0,x.pc m⟩

def Job.copyIndex (j : Job) (i : Nat) :=
  j.imports.length+1+(j.exports.length-j.copies.length)+i

def Job.regularNames (j : Job) :=
  let n := j.copies.length + (j.copies.flatMap CopySlot.aliases).length
  j.privateNames ++ (j.exports.take (j.exports.length-n)).map (·.name)

def Job.copyRows (j : Job) : List Rela := j.copies.indexed.map fun (i,x) =>
  ⟨".bss",x.offset,5,j.copyIndex i,0⟩

/-- A resolver may read its own interposable data through a GOT
slot. Place ordinary data and COPY rows before calls into resolvers.
An imported function can resolve to an IFUNC after interposition. -/
def Job.mayInvoke (j : Job) (sym : Nat) :=
  if sym == 0 then false else
  if sym ≤ j.imports.length then j.indirectDependencies && j.imports[sym-1]?.any (·.kind == 2)
  else j.exports[sym-j.imports.length-1]?.any (·.kind == 10)

def Job.dynamicRows (j : Job) (m : Map) (extra : List Rela) :=
  let rows := j.pointers.map (fun r => Rela.mk r.source r.offset 1 r.sym r.addend) ++ extra
  if !j.extended then rows else
    let (deferred,ordinary) := rows.partition (fun r => j.mayInvoke r.sym)
    ordinary ++ j.copyRows ++ deferred ++ j.indirectRows m

def Job.searchTag (j : Job) := if j.output.newDtags then 29 else 15
def Job.otherTag (j : Job) := if j.output.newDtags then 15 else 29

def Job.jumps (j : Job) := (j.calls.map Reference.sym).eraseDups

def Job.root (j : Job) (b : ByteArray) : Relr.Dynamic.Source :=
  ⟨b,0,if j.startup.isSome || !j.output.named then some j.soname else none⟩

def Job.versions (j : Job) : Versions :=
  let globals := j.exports.indexed.filterMap fun (i,e) =>
    if e.hiddenGlobal then some (j.imports.length+1+i) else none
  -- A loader capability has no corresponding undefined dynamic symbol.
  let libc := ascii "libc.so.6"
  let bare := if j.output.packRelative && j.needed.contains libc then
    [(libc,ascii "GLIBC_ABI_DT_RELR")] else []
  ⟨j.imports,j.exports.map Export.version,j.nodes,globals,
    bare ++ (j.copies.flatMap fun x => x.source::x.aliases).filterMap Import.requirement⟩

def dataLabel (name : Name) : String :=
  if name == ascii ".data.rel.ro" || (ascii ".data.rel.ro.").isPrefixOf name then ".data.rel.ro"
  else ".data"

def sectionLabel (s : Section) := if s.flags == 6 then ".text" else ".data"

def ordinaryPiece (b : ByteArray) (strings : Section) (s : Section) : Except String Piece := do
  let p := number b 40 8 + 64*s.index
  let a := max 1 (number b (p+48) 8)
  let name ← nameAt b strings (number b p 4)
  let supported := (s.flags == 3 && [ascii ".data",ascii ".data.rel"].contains name) ||
    (s.flags == 6 && (name == ascii ".text" || (ascii ".text.").isPrefixOf name))
  need (s.kind == 1 && supported &&
    page % a == 0) "expected ordinary .text or .data with alignment up to one page"
  return ⟨sectionLabel s,s,a,Relr.Store.read (bytes b) s.start s.size⟩

/-- Remove only the relocation tables consumed by the checked frame reader. -/
def contributions (b : ByteArray) (f : FileInfo) (md : LinkObjects.Metadata)
    (readPiece : Section → Except String Piece := ordinaryPiece b md.strings) :
    Except String (List Piece × List Frames.Record × List Section) := do
  let sections := f.sections.toList
  need (sections.all fun s => ![9,17].contains s.kind) "unsupported relocation or group"
  let alloc := sections.filter fun s => s.size > 0 && s.flags &&& 2 != 0
  let mut frames := []
  let mut contributions := []
  for s in alloc do
    let name ← nameAt b md.strings (number b (number b 40 8 + 64*s.index) 4)
    if LinkObjects.isUnwind name then
      let some (part,_) ← LinkObjects.readPart 0 b .runtime f md s | throw "empty unwind section"
      frames := (s.index,← Frames.read [b] part) :: frames
    else
      contributions := (← readPiece s) :: contributions
  let parts := contributions.reverse
  need (decide (parts.map Piece.label).Nodup) "duplicate contribution"
  let tables := sections.filter fun t => t.kind == 4 && !frames.any (·.1 == t.info)
  return (parts,frames.reverse.flatMap Prod.snd,tables)

/-- The command-line spelling is part of an input occurrence. Two
different paths can have byte-identical files without DT_SONAME. -/
structure InputFile where
  bytes : ByteArray
  path : Option Name
  deriving DecidableEq

def InputFile.raw (b : ByteArray) : InputFile := ⟨b,none⟩

def InputFile.ofSource (s : Relr.Dynamic.Source) : InputFile := ⟨s.bytes,s.pathName⟩

def InputFile.source (f : InputFile) (bias : Nat := 0) : Relr.Dynamic.Source :=
  ⟨f.bytes,bias,f.path⟩

def InputFile.place (libs runtime : List InputFile) :=
  (libs ++ runtime).indexed.map fun (i,lib) => lib.source ((i+1)*2^32)

def snapshots (libs runtime : List ByteArray) :=
  (libs ++ runtime).indexed.map fun (i,lib) => Relr.Dynamic.Source.mk lib ((i+1)*2^32) none

end LinkReference.Dynamic
