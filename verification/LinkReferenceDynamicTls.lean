import LinkReferenceDynamic
import DynTlsElf

/-! A leaf shared library exporting TLS definitions. The ordinary
dynamic group reader interprets values as addresses. Use the TLS reader
for these module-relative symbols and the physical template. -/
namespace LinkReference.Dynamic.Tls
open Relr.Elf Relr.Elf.Objects Relr.Dynamic.Tls

def isProvider (f : FileInfo) := f.sections.any fun s => LinkObjects.isTls s.flags

def piece (b : ByteArray) (strings : Section) (s : Section) : Except String Piece := do
  let p := number b 40 8 + 64*s.index
  let a := max 1 (number b (p+48) 8)
  let name ← nameAt b strings (number b p 4)
  let label := if s.kind == 8 then ".tbss" else ".tdata"
  need (s.flags == 0x403 && (s.kind == 1 || s.kind == 8) &&
    name == ascii label && page % a == 0) "expected .tdata or .tbss aligned up to one page"
  let data := if s.kind == 8 then [] else Relr.Store.read (bytes b) s.start s.size
  return ⟨label,s,a,data⟩

/-- Keep the input ordinal in every section identity. The common
packer aligns each fragment before defining the symbol offset. -/
def prepare (soname : Name) (objects : List ByteArray) (now : Bool := false)
    (output : OutputOptions := {}) : Except String Job := do
  need (!soname.isEmpty && !soname.contains 0 && !soname.contains 47) "invalid SONAME"
  let files ← objects.indexed.mapM fun (i,b) => Batch.read objects i b true
  let parts := files.flatMap Batch.ObjectFile.parts
  need (files.all fun f => f.info.sections.all fun s => ![4,9,17].contains s.kind)
    "unsupported TLS relocation or group"
  need (parts.all (fun p => LinkObjects.isTls p.flags) && files.all (·.frames.isEmpty))
    "expected only TLS contributions"
  let groups ← (parts.map Batch.family).eraseDups.mapM (Batch.packGroup files parts 0)
  let defs ← files.indexed.mapM fun (i,f) => (Batch.globals f).mapM fun s => do
    need (s.info == 0x16 && s.other == 0 && s.sect != 0 && !s.name.contains 64)
      "expected strong unversioned TLS definition"
    Batch.rebase groups i s
  let exports := defs.flatten
  need (!exports.isEmpty && decide (exports.map Objects.Symbol.name).Nodup)
    "missing or duplicate TLS exports"
  return {
    soname, pieces := groups.map Batch.Group.piece,
    properties := Properties.merge (files.map Batch.ObjectFile.owner) false,
    exports := exports.map (⟨·,none,false⟩), now, output}

def Published (j : Job) (m : Module) :=
  m.name = j.soname ∧ m.defs = (expected j).drop 1 ∧
  (((plan j).phdrs.filter (fun p => p.segment.kind == 7)).map
    (fun p => (p.segment,p.flags,p.align))) = [(m.segment,4,m.align)]

instance (j : Job) (m : Module) : Decidable (Published j m) := by
  unfold Published
  infer_instance

/-- Witness placement for one module in the existing TLS reader.
Glibc chooses the actual module number and thread blocks at run time. -/
def delta (j : Job) :=
  let h := (plan j).phdrs.find? (fun p => p.segment.kind == 7)
  (h.map fun p => alignTo p.segment.memsz p.align).getD 0

def Covered (j : Job) (m : Module) :=
  let l := plan j
  let h := m.segment
  tlsBase l.spots = h.vaddr ∧
  ∀ p ∈ j.pieces, ∃ s ∈ l.spots, s.pos = addr l.spots p.label ∧ s.pos % p.align = 0 ∧
    h.vaddr ≤ s.pos ∧ s.pos+p.sec.size ≤ h.vaddr+h.memsz ∧
    (if p.sec.kind = 8 then h.vaddr+h.filesz ≤ s.pos else
      s.pos = h.offset+(s.pos-h.vaddr) ∧ s.pos+p.sec.size ≤ h.vaddr+h.filesz ∧
      s.chunk.body = literalCells 0 p.content ∧ p.content.length = p.sec.size)

instance (j : Job) (m : Module) : Decidable (Covered j m) := by
  unfold Covered
  infer_instance

structure Certificate (j : Job) (b : ByteArray) where
  mod : Module
  decoded : provider b 1 (delta j) = .ok mod
  published : Published j mod
  covered : Covered j mod
  present : (plan j).Present b
  protection : Protection.Matches j (plan j).spots b

def audit (j : Job) (b : ByteArray) : Except String (Certificate j b) := do
  match h : provider b 1 (delta j) with
  | .error e => throw e
  | .ok m =>
    if pub : Published j m then
      if ok : (plan j).Present b then
        let prot ← Protection.check j (plan j).spots b
        if cov : Covered j m then return ⟨m,h,pub,cov,ok,prot.down⟩
        throw "invalid TLS template"
      throw "changed TLS field or payload"
    throw "TLS publication differs"

def link (j : Job) : Except String ByteArray := do
  let some b := (plan j).build | throw "invalid TLS layout"
  let _ ← audit j b
  return b

end LinkReference.Dynamic.Tls
