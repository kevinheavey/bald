import LinkReferenceDynamicVersions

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
  exports : List Objects.Symbol
  imports : List Import
  pointers : List Reference
  libraries : List Relr.Dynamic.Source
  needed : List Name
  version : Option Name

def Job.versions (j : Job) : Versions := ⟨j.version,j.imports,j.exports.length⟩

def sectionLabel (s : Section) := if s.flags == 6 then ".text" else ".data"

private def piece (b : ByteArray) (strings : Section) (s : Section) : Except String Piece := do
  let p := number b 40 8 + 64*s.index
  let a := max 1 (number b (p+48) 8)
  let name ← nameAt b strings (number b p 4)
  let supported := (s.flags == 3 && [ascii ".data",ascii ".data.rel"].contains name) ||
    (s.flags == 6 && name == ascii ".text")
  need (s.kind == 1 && supported &&
    page % a == 0) "expected ordinary .text or .data with alignment up to one page"
  return ⟨sectionLabel s,s,a,Relr.Store.read (bytes b) s.start s.size⟩

def prepare (soname : Name) (version : Option Name) (b : ByteArray)
    (libs : List ByteArray) : Except String Job := do
  need (version.all fun n => !n.isEmpty && !n.contains 0 && Relr.Dynamic.VersionTable.hash n != 0)
    "invalid version name"
  need (!soname.isEmpty && !soname.contains 0 && !soname.contains 47) "invalid SONAME"
  let f ← readInfoAs 8 1 b
  let md ← LinkObjects.metadata 0 b .reference f
  let sections := f.sections.toList
  need (sections.all fun s => ![9,17].contains s.kind) "unsupported relocation or group"
  let parts ← (sections.filter fun s => s.size > 0 && s.flags &&& 2 != 0).mapM (piece b md.strings)
  need (decide (parts.map Piece.label).Nodup) "duplicate contribution"
  let globals := f.symbols.toList.filter fun s => s.binding != 0
  need (globals.all fun s => s.other == 0) "unsupported dynamic visibility"
  let (undefs,defs) := globals.partition (·.sect == 0)
  need (!defs.isEmpty && decide (globals.map Objects.Symbol.name).Nodup) "missing or duplicate exports"
  for s in defs do
    let some owner := parts.find? (·.sec.index == s.sect) | throw "missing export contribution"
    need (s.binding == 1 && s.value < owner.sec.size &&
      (s.kind == 0 || s.kind == (if owner.label == ".text" then 2 else 1)))
      "unsupported dynamic definition"
  let sources := libs.indexed.map fun (i,lib) => Relr.Dynamic.Source.mk lib ((i+1)*2^32) none
  let providers ← sources.mapM readLibrary
  let scope := providers.flatMap offers
  let imports ← undefs.mapM (resolveImport scope)
  let tables := sections.filter (·.kind == 4)
  let refs := (← tables.mapM (references b f undefs)).flatten
  need (imports.indexed.all fun (i,_) => refs.any (·.sym == i+1)) "unused undefined name"
  return ⟨soname,parts,defs,imports,refs,sources,providers.map (·.dir.soname),version⟩

end LinkReference.Dynamic
