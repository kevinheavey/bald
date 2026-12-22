import LinkReferenceDynamicRuntimeAbi

/-! Ordinary data next to TLS instructions. A GOT displacement
identifies a GLOB_DAT request. A direct reference keeps its signed
addend relative to the actual COPY destination, including subobjects. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application
open Relr.Elf
open Relr.Store (read)
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open Relr.Dynamic.PltX86 (rip)
open TlsCompare (initial)

def index (o : Image) (a : Import) :=
  o.raw.indexed.findIdx fun (i,d) =>
    d.name == a.name && o.ver.entries[i]? == some (a.version.map fun v => ⟨v,false,some a.provider⟩)

def ordinary (x : Subject) (a : Import) :=
  a.kind != 6 && !a.provider.isEmpty && !x.system a.provider

def gotUses (x : Subject) :=
  x.job.fixups.indirect.filterMap fun r => do
    let a ← x.job.imports[r.sym-1]?
    guard (0 < r.sym && a.kind == 1 && ordinary x a)
    return (r,a)

def copyUses (x : Subject) :=
  x.job.direct.filterMap fun r => do
    guard (r.source == ".text" && r.label == ".bss")
    let c ← x.job.copies.find? (·.offset == r.value)
    return (r,c)

def slot (o : Image) (p : Position) (r : Access) :=
  let q := p.pc r.offset
  rip (q+r.operand.width) (peek 4 (initial o) q)

def Got (o : Image) (rs : List Record) (p : Position) (r : Access) (a : Import) :=
  let op := r.operand
  let q := p.pc r.offset
  let k := slot o p r
  op.branch = false ∧ op.opcode.length ≤ r.offset ∧
  covers p.label (r.offset-op.opcode.length) (op.opcode.length+op.width) = true ∧
  op.opcode.length ≤ q ∧ Code o rs (q-op.opcode.length) (op.opcode.length+op.width) ∧
  read (initial o) (q-op.opcode.length) op.opcode.length = op.opcode ∧
  read (initial o) (q+4) op.trailing.length = op.trailing ∧
  Relative (initial o) q (q+op.width) k ∧ Record.mk k 6 (index o a) 0 false ∈ rs

instance (o rs p r a) : Decidable (Got o rs p r a) := by unfold Got; infer_instance

def CopiedField (o : Image) (rs : List Record) (p : Position) (r : Direct) (c : CopySlot) :=
  let i := index o c.source
  r.branch = false ∧ Code o rs (p.pc r.offset) 4 ∧
  ∃ d ∈ o.raw[i]?, Record.mk d.value 5 i 0 false ∈ rs ∧
    0 ≤ (d.value : Int)+r.addend+4 ∧
    Target o (p.pc r.offset) ((d.value : Int)+r.addend+4).toNat

instance (o rs p r c) : Decidable (CopiedField o rs p r c) := by unfold CopiedField; infer_instance

def Operands (x : Subject) (o : Image) (rs : List Record) (p : Position) :=
  (∀ u ∈ gotUses x, covers p.label u.1.offset 4 = true → Got o rs p u.1 u.2) ∧
  ∀ u ∈ copyUses x, covers p.label u.1.offset 4 = true → CopiedField o rs p u.1 u.2

instance (x o rs p) : Decidable (Operands x o rs p) := by unfold Operands; infer_instance

end LinkReference.Dynamic.RuntimeCompare.Application
