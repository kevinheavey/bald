import LinkReferenceDynamicVersions
import LinkReferenceUnwind

/-! Dynamic links start at ELF snapshots. Keep the original symbol rows
and input section offsets until the output addresses are known. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Elf.Objects

structure Piece where
  label : String
  sec : Section
  align : Nat
  content : List Nat

structure Job where
  soname : Name
  pieces : List Piece
  exports : List Export
  imports : List Import := []
  pointers : List Reference := []
  calls : List Reference := []
  startup : Option (Name × Nat) := none
  libraries : List Relr.Dynamic.Source := []
  needed : List Name := []
  ranges : List LinkObjects.Unwind.Span := []
  now : Bool := false
  runpath : Option Name := none

def Job.jumps (j : Job) := (j.calls.map Reference.sym).eraseDups

def Job.root (j : Job) (b : ByteArray) : Relr.Dynamic.Source :=
  ⟨b,0,j.startup.map fun _ => j.soname⟩

def Job.versions (j : Job) : Versions := ⟨j.imports,j.exports.map Export.version⟩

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

def snapshots (libs runtime : List ByteArray) :=
  (libs ++ runtime).indexed.map fun (i,lib) => Relr.Dynamic.Source.mk lib ((i+1)*2^32) none

def inputs (soname : Name) (version interp : Option Name) (b : ByteArray)
    (libs : List ByteArray) (runtime : List ByteArray := []) : Except String (Job × List Frames.Record) := do
  need (version.all versionNameOk) "invalid version name"
  need (!soname.isEmpty && !soname.contains 0 && !soname.contains 47) "invalid SONAME"
  let f ← readInfoAs 8 1 b
  let md ← LinkObjects.metadata 0 b .reference f
  let (parts,frames,tables) ← contributions b f md
  let globals := f.symbols.toList.filter fun s => s.binding != 0
  need (globals.all fun s => s.other == 0) "unsupported dynamic visibility"
  let (undefs,defs) := globals.partition (·.sect == 0)
  need (!defs.isEmpty && decide (globals.map Objects.Symbol.name).Nodup) "missing or duplicate exports"
  for s in defs do
    let some owner := parts.find? (·.sec.index == s.sect) | throw "missing export contribution"
    need (s.binding == 1 && s.value < owner.sec.size &&
      (s.kind == 0 || s.kind == (if owner.label == ".text" then 2 else 1)))
      "unsupported dynamic definition"
  let exports ← exportsOf defs version
  let startup ← interp.mapM fun path => do
    need (path.head? == some 47 && !path.contains 0 && path.length < 4096 &&
      exports.all (·.version.isNone))
      "invalid interpreter or PIE version"
    let some start := defs.find? (·.name == ascii "_start") | throw "missing _start"
    need (parts.any fun p => p.label == ".text" && p.sec.index == start.sect) "non-code _start"
    pure (path,start.value)
  -- Runtime snapshots participate only when reached by DT_NEEDED.
  -- The regular object's undefined symbols see direct inputs alone.
  let sources := snapshots libs runtime
  let providers ← (sources.take libs.length).mapM readLibrary
  let scope := providers.flatMap offers
  let resolved ← undefs.mapM (resolveImport scope)
  let refs := (← tables.mapM (references b f undefs)).flatten
  let (imports,refs) ← importSlots resolved refs
  let (calls,pointers) := refs.partition Reference.call
  need (calls.all fun r => imports[r.sym-1]?.any fun i => i.kind == 2) "expected function import"
  need (decide (calls.map Reference.offset).Nodup &&
    calls.all fun r => calls.all fun s =>
      r.offset == s.offset || r.offset+5 ≤ s.offset || s.offset+5 ≤ r.offset)
    "overlapping PLT32 instructions"
  let j : Job :=
    {soname, pieces := parts, exports, imports, pointers, calls, startup,
     libraries := sources, needed := providers.map (·.dir.soname)}
  return (j,frames)

end LinkReference.Dynamic
