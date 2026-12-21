import LinkReferenceDynamicHandle

/-! Reserve executable storage for data referenced directly by PC32.
Allocate once per resolved import, then redirect *all* spellings and
operand kinds in the regular inputs to that same definition. -/
namespace LinkReference.Dynamic.Batch
open Relr.Elf Relr.Elf.Objects

structure Symbols where
  defs : List Objects.Symbol
  exports : List Export
  imports : List Import
  indices : List (Name × Nat)
  weak : List Import

namespace Copies

/-- Consider only live ordinary code contributions. PC32 in .eh_frame
and other metadata does not introduce a data import. -/
def requested (syms : Symbols) (files : List ObjectFile) (addresses : List Import) :
    List Import := Id.run do
  let mut result := []
  for f in files do
    for part in f.parts do
      if family part != ".text" then continue
      let some s := f.info.sections[part.block.id%65536]? | continue
      for row in LinkObjects.rowOffsets f.info s do
        if number f.data (row+8) 4 != 2 then continue
        let some ref := f.info.symbols[number f.data (row+12) 4]? | continue
        if ref.sect != 0 || ref.binding == 0 then continue
        let some i := syms.indices.lookup ref.name | continue
        let some imp := syms.imports[i-1]? | continue
        if imp.kind == 1 && !addresses.contains imp then result := imp :: result
  return result.reverse.eraseDups

def reserve (providers : List Relr.Dynamic.Dso) (base : Nat) (imp : Import) :
    Except String CopySlot := do
  let some d := providers.find? (·.dir.soname == imp.provider) | throw "missing COPY provider"
  let [(i,s)] := d.symbols.indexed.filter fun (_,s) =>
    Relr.Dynamic.publicRow s && s.name == imp.name && s.versionName == imp.version
    | throw "missing or ambiguous COPY source"
  let some row := d.raw[i]? | throw "missing COPY definition"
  let some table := d.dir.ts.lookup 6 | throw "missing COPY symbol table"
  let size := peek 8 d.mem (table+24*i+16)
  need (row.info%16 == 1 && s.visibility == 0 && row.shndx < 0xff00 &&
    size > 0 && d.dir.ss.any fun h => h.kind == 1 && h.vaddr ≤ row.value &&
      row.value+size ≤ h.vaddr+h.memsz) "expected a sized, preemptible COPY source"
  -- Page-aligned load biases preserve this alignment even without
  -- section headers. Never assume a larger alignment than the mapping.
  let a := Nat.gcd page row.value
  let off := alignTo base a
  need (off+size < 2^47) "COPY storage too large"
  return ⟨imp,off,size,a,row.info⟩

def install (gs : List Group) (syms : Symbols) (files : List ObjectFile)
    (providers : List Relr.Dynamic.Dso) (addresses : List Import) :
    Except String (List Group × Symbols × List CopySlot) := do
  let copies := requested syms files addresses
  if copies.isEmpty then return (gs,syms,[])
  need (decide (copies.map Import.name).Nodup && copies.all fun i =>
    !syms.exports.any (·.name == i.name)) "ambiguous executable COPY alias"
  let g := (gs.find? (·.piece.label == ".bss")).getD
    ⟨⟨".bss",⟨files.length*65536+2,8,3,0,0,0,0,0⟩,1,[]⟩,[]⟩
  let p := g.piece
  let mut size := p.sec.size
  let mut align := p.align
  let mut acc := []
  for imp in copies do
    let x ← reserve providers size imp
    size := x.offset+x.size
    align := max align x.align
    acc := x::acc
  let slots := acc.reverse
  let group := {g with piece := {p with align,sec := {p.sec with size}}}
  let groups := (gs.filter (·.piece.label != ".bss")) ++ [group]
  let defs := slots.map fun x =>
    Objects.Symbol.mk x.source.name p.sec.index x.info 0 x.offset x.size
  let exports := defs.zipWith (fun d x =>
    Export.mk d (x.source.version.map (⟨·,false,some x.source.provider⟩)) false) slots
  let kept := syms.imports.filter (!copies.contains ·)
  let adjust := fun (i : Nat) =>
    match syms.imports[i-1]? with
    | none => kept.length + (i-syms.imports.length)
    | some imp =>
      if copies.contains imp then kept.length+1+syms.defs.length+copies.idxOf imp
      else kept.idxOf imp+1
  let indices := syms.indices.map fun (n,i) => (n,adjust i)
  return (groups,⟨syms.defs++defs,syms.exports++exports,kept,indices,
    syms.weak.filter kept.contains⟩,slots)

end Copies
end LinkReference.Dynamic.Batch
