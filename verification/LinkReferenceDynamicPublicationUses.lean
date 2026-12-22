import LinkReferenceDynamicPublicationMixed
import LinkReferenceDynamicCompare

/-! Check the original instruction fields, including PC32 references to
the actual COPY destinations and branches to local IFUNC stubs. Every
physical relocation in the root must be reached from an input use. -/
namespace LinkReference.Dynamic.Publication.MixedPair
open Relr.Elf Relr.Store Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Flow.Input (Section)
open Relr.Dynamic.Runtime (Record)

def reference (j : Job) (o : Image) (i k : Nat) :=
  let name := (j.imports.map Import.name ++ j.exports.map (·.name))[i-1]?
  i != 0 && k != 0 && o.raw[k]?.any fun r =>
    some r.name == name && j.versions.entries[i]?.join == o.ver.entries[k]?.join &&
    (r.shndx == 0) == (i ≤ j.imports.length)

def copyRows (o : Image) := (Resolver.Records o).filter (·.kind == 5)

def copyAt (o : Image) (x : CopySlot) : Option Record := do
  let [r] := (copyRows o).filter fun r => (Runtime.atIndex o r.index).any fun d =>
    d.sym.name == x.source.name && d.sym.versionName == x.source.version | none
  return r

def required (libs : List Image) (x : CopySlot) : Option Nat := do
  let [o] := libs.filter (·.dir.soname == x.source.provider) | none
  let [e] := (Runtime.entries [o]).filter fun e => publicRow e.sym && Copies.key e == x.source | none
  (alignment o e).toOption

def CopiesAt (j : Job) (o : Image) (libs : List Image) (cs : List Runtime.Cell) :=
  (j.copies.filterMap (copyAt o)).Perm (copyRows o) ∧
  ∀ ix ∈ j.copies.indexed, ∃ r ∈ (copyAt o ix.2).toList,
    ∃ a ∈ (required libs ix.2).toList, a > 0 ∧
      Copies.Actual j o libs cs ix.1 ix.2 r.offset r.index a

instance (j o libs cs) : Decidable (CopiesAt j o libs cs) := by unfold CopiesAt; infer_instance

def target (j : Job) (o : Image) (r : Direct) : Option Nat := do
  if r.label == ".bss" then
    if let some x := j.copies.find? (·.offset == r.value) then return (← copyAt o x).offset
  let s ← (named o r.label).toOption
  guard (r.value ≤ s.size)
  return s.addr+r.value

def plain (j : Job) (r : Direct) :=
  !(j.resolvers.calls.any (·.1 == r.offset) || j.resolvers.accesses.any (·.field == r.offset))

def DirectAt (j : Job) (o : Image) (t : Section) (r : Direct) :=
  r.source = ".text" ∧ (plain j r →
    r.offset+4 ≤ t.size ∧ ∃ p ∈ (target j o r).toList,
      LinkLayout.Form.signed.extend (number o.src.bytes (t.off+r.offset) 4) + (t.addr : Int) +
        r.offset = p + r.addend)

instance (j o t r) : Decidable (DirectAt j o t r) := by unfold DirectAt; infer_instance

def field (o : Image) (t : Section) (off width : Nat) : Except String Nat := do
  need (off+width ≤ t.size) "field outside text"
  let next := t.addr+off+width
  let bits := number o.src.bytes (t.off+off) 4
  let p := PltX86.rip next bits
  need (PltX86.disp p next == bits) "out-of-range displacement"
  return p

def atSite (o : Image) (p : Nat) : Except String Record := do
  let [r] := (Resolver.Records o).filter (·.offset == p) | throw "expected a unique physical record"
  return r

def through (o : Image) (pc : Nat) : Except String Record := do
  let insn ← code o pc 6
  need (insn.take 2 == [255,37]) "invalid IFUNC stub"
  atSite o (PltX86.rip (pc+6) (Relr.value (insn.drop 2)))

def jump (j : Job) (o : Image) (t : Section) (c : Reference) : Except String Record := do
  let pc ← field o t c.offset 4
  let head ← code o pc 4
  let split := head == [243,15,30,250]
  need (!j.ibt || split) "missing ENDBR64"
  let hot ← through o (if split then pc+4 else pc)
  need (reference j o c.sym hot.index && [6,7].contains hot.kind) "wrong PLT target"
  if hot.kind == 7 then
    let entries := (Resolver.Records o).filter (·.plt)
    let ith := fun i => entries[i]?.map fun r => (r.offset,r)
    let (_,cold) ← Compare.stubAt o.dir (memory o.src o.dir) ith (code o) pc
    need (cold == hot) "different lazy path"
  return hot

def operand (o : Image) (t : Section) (off : Nat) (op : GotOperand) : Except String Record := do
  need (decide (op.Intact o.src.bytes (t.off+off))) "changed GOT operand"
  atSite o (← field o t off op.width)

def relative (o : Image) (r : Record) (label : String) (delta : Nat) : Except String Unit := do
  let dst ← named o label
  need (r.kind == 8 && delta < dst.size && r.addend == dst.addr+delta) "wrong RELATIVE target"

def indirect (t : Section) (r : Record) (offset : Nat) : Except String Unit :=
  need (r.kind == 37 && r.index == 0 && offset < t.size && r.addend == t.addr+offset)
    "wrong IRELATIVE resolver"

/-- Generated local stubs can be placed in a PLT instead of after .text.
Check their actual jump path in either case. -/
def routes (j : Job) (o : Image) (t : Section) : Except String (List Record) := do
  let mut rows := copyRows o
  for c in j.calls do rows := (← jump j o t c)::rows
  for a in j.fixups.indirect do
    let r ← operand o t a.offset a.operand
    need (r.kind == 6 && reference j o a.sym r.index) "wrong GOT symbol"
    rows := r::rows
  for a in j.fixups.fixed do
    let r ← operand o t a.offset a.operand
    relative o r a.anchor.label a.anchor.offset
    rows := r::rows
  for p in j.pointers do
    let r ← atSite o ((← named o p.source).addr+p.offset)
    need (r.kind == 1 && r.addend == p.addend && reference j o p.sym r.index)
      "wrong symbolic data pointer"
    rows := r::rows
  for p in j.fixups.locals do
    let r ← atSite o ((← named o p.source).addr+p.offset)
    relative o r p.label p.addend
    rows := r::rows
  for a in j.resolvers.slots do
    if a.source != ".got" then
      let r ← atSite o ((← named o a.source).addr+a.offset)
      indirect t r a.resolver
      rows := r::rows
  for a in j.resolvers.accesses do
    if !(j.resolvers.calls.any (·.2+2 == a.field)) then
      let r ← operand o t a.field a.operand
      indirect t r a.slot.resolver
      rows := r::rows
  for (p,q) in j.resolvers.calls do
    let some a := j.resolvers.accesses.find? (·.field == q+2) | throw "unknown IFUNC stub"
    let r ← through o (← field o t p 4)
    indirect t r a.slot.resolver
    rows := r::rows
  return rows

def entry (j : Job) (o : Image) (t : Section) : Except String Unit := do
  let b := o.src.bytes
  match j.startup with
  | none => need (o.src.library o.dir && !o.dir.ss.any (·.kind == 3)) "expected shared object"
  | some (path,off) =>
    let [s] := o.dir.ss.filter (·.kind == 3) | throw "missing interpreter"
    need (number b 24 8 == t.addr+off && off < t.size && s.filesz == path.length+1 &&
      s.offset+s.filesz ≤ b.size && read (bytes b) s.offset s.filesz == path++[0])
      "different interpreter or entry"

def body (j : Job) (o : Image) (t : Section) : Except String Unit := do
  let some text := j.pieces.find? (·.label == ".text") | throw "missing text input"
  let n := j.resolvers.calls.foldl (fun k c => min k c.2) text.content.length
  let xs ← code o t.addr n
  let fields := j.calls.map Reference.offset ++ j.direct.map Direct.offset ++
    j.fixups.indirect.map Access.offset ++ j.fixups.fixed.map FixedAccess.offset
  need (n ≤ t.size && t.addr%text.align == 0 && (text.content.zip xs).indexed.all fun (i,x,y) =>
    x == y || (x == 0 && !j.textRanges.isEmpty && !(j.textRanges.any fun (p,q) => p ≤ i && i < q)) ||
    fields.any fun off => off ≤ i && i < off+4) "different input instructions"
  for p in j.pieces do
    if p.sec.size == 0 || [".got",".text",".eh_frame",".eh_frame_hdr",".bss"].contains p.label then
      continue
    let s ← named o p.label
    let rs := (Resolver.Records o).filter fun r => r.kind != 5 && !r.padding
    need (p.content.length ≤ s.size && p.content.indexed.all fun (i,x) =>
      x == bytes o.src.bytes (s.off+i) || rs.any fun r => r.offset ≤ s.addr+i && s.addr+i < r.offset+8)
      s!"different literals in {p.label}"

def References (j : Job) (o : Image) :=
  ∀ x ∈ j.copies, ∀ row ∈ (copyAt o x).toList, ∃ r ∈ j.direct,
    r.label = ".bss" ∧ r.value = x.offset ∧ r.branch = false ∧ plain j r ∧
      target j o r = some row.offset

instance (j o) : Decidable (References j o) := by unfold References; infer_instance

structure Inputs (j : Job) (o : Image) where
  text : Section
  found : named o ".text" = .ok text
  start : entry j o text = .ok ()
  intact : body j o text = .ok ()
  direct : ∀ r ∈ j.direct, DirectAt j o text r
  references : References j o
  rows : List Record
  followed : routes j o text = .ok rows
  covered : rows.eraseDups.Perm ((Resolver.Records o).filter (!·.padding))

def inputs (j : Job) (o : Image) : Except String (Inputs j o) := do
  let ⟨t,ht⟩ ← Extended.witness (named o ".text")
  let ⟨(),start⟩ ← Extended.witness (entry j o t)
  let ⟨(),intact⟩ ← Extended.witness (body j o t)
  let ⟨direct⟩ ← Extended.require (∀ r ∈ j.direct, DirectAt j o t r) "wrong PC32 target"
  let ⟨refs⟩ ← Extended.require (References j o) "missing direct COPY use"
  let ⟨rows,followed⟩ ← Extended.witness (routes j o t)
  let ⟨covered⟩ ← Extended.require (rows.eraseDups.Perm ((Resolver.Records o).filter (!·.padding)))
    "relocation without input use"
  return ⟨t,ht,start,intact,direct,refs,rows,followed,covered⟩

end LinkReference.Dynamic.Publication.MixedPair
