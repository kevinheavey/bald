import LinkPlan
import RelrObjects

/-! Static ELF64. Names are length-sensitive base-257 numbers, with no
hashing. Local labels can locate an input section even when its weak
global definition loses. The input reader never sees an output file. -/
namespace LinkObjects
open LinkPlan LinkResolve LinkLayout Relr.Elf Relr.Elf.Objects

abbrev ResultOf := Except String

def key (name : List Nat) := name.foldl (fun n b => n * 257 + b + 1) 0
def settingName := "setting".toList.map Char.toNat
def entry := key ("_start".toList.map Char.toNat)

structure Part where
  block : Block
  size : Nat
  flags : Nat
  labels : List Symbol

structure UnitFile where
  object : Object
  parts : List Part

def kindOf : Nat → ResultOf Kind
  | 1 => return .abs64
  | 2 => return .pc32
  | 4 => return .plt32
  | 10 => return .abs32
  | 11 => return .signed32
  | 24 => return .pc64
  | _ => throw "unsupported x86-64 relocation"

structure SizeSite where
  sectionId : Nat
  offset : Nat
  key : Nat
  wide : Bool
  addend : Int
  deriving DecidableEq

/-- Keep SIZE distinct from absolute fields, including when marking
the bytes that must not also be copied as literals. -/
def sitesOf (b : ByteArray) (file : FileInfo) (sec : Section) (id : Nat) :
    ResultOf (List Site × List SizeSite) := do
  let mut rs : List Site := []
  let mut sizes : List SizeSite := []
  for t in file.sections do
    if t.info != sec.index || (t.kind != 4 && t.kind != 9) then continue
    need (t.kind == 4 && t.stride == 24 && t.size % 24 == 0 && t.link == file.table)
      "expected RELA"
    for j in [:t.size/24] do
      let p := t.start + j*24
      let off := number b p 8
      let code := number b (p+8) 4
      let some sym := file.symbols[number b (p+12) 4]? | throw "bad symbol index"
      need (sym.binding == 1 || sym.binding == 2) "expected external binding"
      let addend := signed64 (number b (p+16) 8)
      if code == 32 || code == 33 then
        need (off + (if code == 33 then 8 else 4) ≤ sec.size) "out-of-section SIZE"
        sizes := ⟨id, off, key sym.name, code == 33, addend⟩ :: sizes
      else
        let kind ← kindOf code
        need (off + kind.form.width ≤ sec.size) "out-of-section relocation"
        rs := ⟨id, off, kind, some (key sym.name), addend⟩ :: rs
  let mut allSites := rs
  for j in [:sec.size] do
    if rs.any (fun r => decide (r.offset ≤ j ∧ j < r.offset + r.kind.form.width)) then continue
    if sizes.any (fun r => decide (r.offset ≤ j ∧ j < r.offset + (if r.wide then 8 else 4))) then continue
    allSites := ⟨id, j, .literal, none, bytes b (sec.start+j)⟩ :: allSites
  return (allSites.reverse, sizes.reverse)

def readUnit (idx : Nat) (b : ByteArray) : ResultOf (UnitFile × List SizeSite) := do
  let f ← readInfoAs 8 1 b
  let some strings := f.sections[number b 62 2]? | throw "missing section names"
  need (strings.kind == 3) "expected section name table"
  let sid := fun (n : Nat) => idx * 65536 + n
  let mut defs := []
  let mut refs := []
  let mut groups := []
  for sec in f.sections do
    if sec.kind != 17 then continue
    need (sec.link == f.table && sec.size ≥ 8 && sec.size % 4 == 0 &&
      number b sec.start 4 == 1) "expected COMDAT"
    let some sym := f.symbols[sec.info]? | throw "bad group signature"
    let ids := (List.range (sec.size/4 - 1)).map fun j =>
      sid (number b (sec.start+4+j*4) 4)
    need (!sym.name.isEmpty && ids.all fun id =>
      decide (sid 0 < id ∧ id < sid f.sections.size)) "out-of-file COMDAT member"
    groups := Group.mk (key sym.name) ids :: groups
  for i in [:f.symbols.size] do
    let some sym := f.symbols[i]? | throw "missing symbol"
    if sym.binding == 0 then continue
    let some st := f.sections[f.table]? | throw "missing symtab"
    let info := st.start + i*24
    need ((sym.binding == 1 || sym.binding == 2) && !sym.name.isEmpty &&
      number b (info+5) 1 == 0 && number b (info+4) 1 % 16 ≤ 2)
      "expected ordinary default-visible name"
    if sym.sect == 0 then
      refs := Ref.mk (key sym.name) (sym.binding == 2) :: refs
    else
      let some sec := f.sections[sym.sect]? | throw "bad definition section"
      need (sym.value + sym.size ≤ sec.size) "out-of-section symbol"
      defs := Defn.mk (key sym.name) (sid sym.sect) sym.value (sym.binding == 2) :: defs
  let obj : Object := ⟨groups.reverse, defs.reverse, refs.reverse⟩
  let mut parts := []
  let mut sizes := []
  for sec in f.sections do
    if sec.size == 0 || sec.flags &&& 2 == 0 then continue
    let off := number b 40 8 + sec.index*64
    let name ← nameAt b strings (number b off 4)
    if name == ".eh_frame".toList.map Char.toNat then
      need (sec.flags == 2 && sec.kind == 1) "invalid unwind section"
      continue
    need (sec.kind == 1 && sec.flags &&& 0xdf8 == 0 && sec.flags < 4096)
      "expected ordinary allocated PROGBITS"
    let id := sid sec.index
    let (sites,extra) ← sitesOf b f sec id
    sizes := extra.reverse ++ sizes
    let labels := f.symbols.toList.filter fun sym => sym.sect == sec.index && !sym.name.isEmpty
    parts := Part.mk ⟨obj,id,sites⟩ sec.size sec.flags labels :: parts
  return (⟨obj,parts.reverse⟩, sizes.reverse)

/-- The ordinary certificate has no size oracle. Keep rejecting these
inputs unless the caller uses both results of readUnit. -/
def unitFile (idx : Nat) (b : ByteArray) : ResultOf UnitFile := do
  let (u,sizes) ← readUnit idx b
  need sizes.isEmpty "unsupported x86-64 relocation"
  return u

structure Job where
  source : Source
  parts : List Part
  start : Defn
  setting : Option Nat

def decode (reg arc : List ByteArray) (setting : Option Nat) :
    ResultOf (Input × List Part) := do
  let units ← (reg ++ arc).enum.mapM fun (j,b) => unitFile j b
  let objs := units.map UnitFile.object
  -- Section zero is reserved for optional absolute assignments.
  let extra : List Object := match setting with
    | none => []
    | some value => [⟨[],[⟨key settingName,0,value,false⟩],[]⟩]
  let i : Input := ⟨extra ++ objs.take reg.length, objs.drop reg.length⟩
  -- A definition gives each archive member a distinct file-qualified
  -- identity. Without one, membership by Object equality could alias an
  -- unrelated regular file consisting solely of literals.
  need (i.archive.all fun o => !o.defs.isEmpty) "empty archive index member"
  return (i, units.bind UnitFile.parts)

def parseInputs (reg arc : List ByteArray) (gc : Bool) (setting : Option Nat) : ResultOf Job := do
  let (i, parts) ← decode reg arc setting
  need (valid i) "unresolved symbol or duplicate definition"
  let some d := lookup i entry | throw "entry missing"
  let s : Source := ⟨i, parts.map Part.block, [d.sectionId], gc⟩
  let ids := (kept s (lookup i)).map Block.id
  let active := parts.filter (fun p => ids.contains p.block.id)
  need (ids.contains d.sectionId && !active.isEmpty &&
    active.all (fun p => p.block.sites.all fun a =>
      match a.key with
      | none => true
      | some k => match lookup i k with
        | some t => t.sectionId == 0 || ids.contains t.sectionId
        | none => false)) "missing live target"
  return ⟨s,active,d,setting⟩

end LinkObjects
