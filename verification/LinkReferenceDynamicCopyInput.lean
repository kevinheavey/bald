import LinkReferenceDynamicHandle
import LinkReferenceDynamicCopyAlias

/-! Reserve executable storage for data referenced directly by PC32.
Allocate once per provider address, then redirect *all* spellings and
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
      let some s := f.info.sections[part.block.id%LinkIndex.stride]? | continue
      for row in f.rows s do
        if number f.data (row+8) 4 != 2 then continue
        let some ref := f.info.symbols[number f.data (row+12) 4]? | continue
        if ref.sect != 0 || ref.binding == 0 then continue
        let some i := syms.indices.lookup ref.name | continue
        let some imp := syms.imports[i-1]? | continue
        if imp.kind == 1 && !addresses.contains imp then result := imp :: result
  return result.reverse.eraseDups

open Relr.Dynamic.Runtime (Entry)
open LinkReference.Dynamic.Copies (key object eligible)

def regularNames (syms : Symbols) :=
  syms.defs.map fun d => d.name.takeWhile (· != 64)

def reserve (providers : List Relr.Dynamic.Mixed.Image) (rows : List Entry) (syms : Symbols)
    (base : Nat) (imp : Import) : Except String CopySlot := do
  let some d := providers.find? (·.dir.soname == imp.provider) | throw "missing COPY provider"
  let [s] := rows.filter (fun s => Relr.Dynamic.publicRow s.sym && key s == imp)
    | throw "missing or ambiguous COPY source"
  need (object s && s.size > 0) "expected a sized, preemptible COPY source"
  let names := regularNames syms
  let group := rows.filter fun a => eligible names rows s a &&
    (!a.sym.hiddenVersion || syms.imports.contains (key a))
  need (group.any (fun a => key a == imp) && decide (group.map key).Nodup)
    "ambiguous executable COPY alias"
  -- Cover the largest alias, including any bytes beyond the first
  -- requested object. Prefer the requested row when lengths agree.
  let owner := group.foldl (fun x y => if x.size < y.size then y else x) s
  let aliases := (group.map key).erase (key owner)
  let v := owner.raw.value
  need (d.dir.ss.any fun h => h.kind == 1 && h.vaddr ≤ v && v+owner.size ≤ h.vaddr+h.memsz)
    "expected a sized, preemptible COPY source"
  let a := Nat.gcd page v
  let off := alignTo base a
  need (off+owner.size < 2^47) "COPY storage too large"
  return ⟨key owner,off,owner.size,a,owner.raw.info,aliases⟩

def definition (rows : List Entry) (sectionId : Nat) (x : CopySlot) (i : Import) :
    Except String Export := do
  let [a] := rows.filter (fun a => object a && key a == i) | throw "ambiguous COPY name"
  let defn := Objects.Symbol.mk i.name sectionId a.raw.info 0 x.offset a.size
  return ⟨defn,i.version.map (⟨·,false,some i.provider⟩),false⟩

def install (gs : List Group) (syms : Symbols) (files : List ObjectFile)
    (providers : List Relr.Dynamic.Mixed.Image) (addresses : List Import) :
    Except String (List Group × Symbols × List CopySlot) := do
  let copies := requested syms files addresses
  if copies.isEmpty then return (gs,syms,[])
  let rows := Relr.Dynamic.Runtime.entries providers
  let g := (gs.find? (·.piece.label == ".bss")).getD
    ⟨⟨".bss",⟨2 + LinkIndex.stride * files.length,8,3,0,0,0,0,0⟩,1,[]⟩,[]⟩
  let p := g.piece
  let mut size := p.sec.size
  let mut align := p.align
  let mut acc : List CopySlot := []
  for imp in copies do
    if acc.any (fun x => x.source == imp || x.aliases.contains imp) then continue
    let x ← reserve providers rows syms size imp
    size := x.offset+x.size
    align := max align x.align
    acc := x::acc
  let slots := acc.reverse
  let group := {g with piece := {p with align,sec := {p.sec with size}}}
  let groups := (gs.filter (·.piece.label != ".bss")) ++ [group]
  -- The primaries form the suffix addressed by Job.copyIndex.
  let entries := (slots.flatMap fun x => x.aliases.map (x,·)) ++ slots.map (fun x => (x,x.source))
  let moved := entries.map Prod.snd
  need (decide (moved.map fun i => (i.name,i.version)).Nodup) "duplicate COPY name"
  let exports ← entries.mapM fun (x,i) => definition rows p.sec.index x i
  let defs := exports.map Export.toSymbol
  let kept := syms.imports.filter (!moved.contains ·)
  let adjust := fun (i : Nat) =>
    match syms.imports[i-1]? with
    | none => kept.length + (i-syms.imports.length)
    | some imp =>
      if moved.contains imp then kept.length+1+syms.defs.length+moved.idxOf imp
      else kept.idxOf imp+1
  let indices := syms.indices.map fun (n,i) => (n,adjust i)
  return (groups,⟨syms.defs++defs,syms.exports++exports,kept,indices,
    syms.weak.filter kept.contains⟩,slots)

end Copies
end LinkReference.Dynamic.Batch
