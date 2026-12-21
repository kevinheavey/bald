import LinkReferenceDynamicLayout
import DynLazyGroup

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

def sectionLabel (s : Section) := if s.flags == 6 then ".text" else ".data"

private def piece (b : ByteArray) (strings : Section) (s : Section) : Except String Piece := do
  let p := number b 40 8 + 64*s.index
  let a := max 1 (number b (p+48) 8)
  let name ← nameAt b strings (number b p 4)
  need (s.kind == 1 && (s.flags == 3 || s.flags == 6) && name == ascii (sectionLabel s) &&
    page % a == 0) "expected ordinary .text or .data with alignment up to one page"
  return ⟨sectionLabel s,s,a,Relr.Store.read (bytes b) s.start s.size⟩

def prepare (soname : Name) (b : ByteArray) : Except String Job := do
  need (!soname.isEmpty && !soname.contains 0 && !soname.contains 47) "invalid SONAME"
  let f ← readInfoAs 8 1 b
  let md ← LinkObjects.metadata 0 b .reference f
  let sections := f.sections.toList
  need (sections.all fun s => ![4,9,17].contains s.kind) "unsupported relocation or group"
  let parts ← (sections.filter fun s => s.size > 0 && s.flags &&& 2 != 0).mapM (piece b md.strings)
  need (decide (parts.map Piece.label).Nodup) "duplicate contribution"
  let defs := f.symbols.toList.filter fun s => s.binding != 0
  need (!defs.isEmpty && decide (defs.map Objects.Symbol.name).Nodup) "missing or duplicate exports"
  for s in defs do
    let some owner := parts.find? (·.sec.index == s.sect) | throw "missing export contribution"
    need (s.binding == 1 && s.value < owner.sec.size &&
      (s.kind == 0 || s.kind == (if owner.label == ".text" then 2 else 1)))
      "unsupported dynamic definition"
  return ⟨soname,parts,defs⟩

end LinkReference.Dynamic
