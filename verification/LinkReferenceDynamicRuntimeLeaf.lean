import LinkReferenceDynamicRuntimeTemplate
import LinkReferenceDynamicTls

/-! Compare a storage-only dependency without manufacturing a caller.
The hash table can enumerate definitions in a different order. Keep
the complete template, ABI alignment and every named object extent. -/
namespace LinkReference.Dynamic.RuntimeCompare.Leaf
open Relr.Elf
open Relr.Dynamic.Tls (Module provider lookup)
open Relr.Dynamic.Mixed (Image)

def Published (j : Job) (b : ByteArray) (m : Module) (o : Image) :=
  o.src.elfType = 3 ∧ o.src.machine = 62 ∧ number b 24 8 = 0 ∧
  (o.dir.ss.any (·.kind == 3)) = false ∧
  ((o.dir.ts.lookup 0x6ffffffb).getD 0).testBit 27 = false ∧
  Relr.Dynamic.validTags 62 true o.dir.ts true = true ∧
  TlsUse.Public.Template b o ∧ m.file = b ∧ m.name = j.soname ∧
  m.defs = o.raw.drop 1 ∧ (m.defs.map (·.name)).Perm (j.exports.map (·.name))

instance (j b m o) : Decidable (Published j b m o) := by unfold Published; infer_instance

structure Library (j : Job) (b : ByteArray) where
  mod : Module
  decoded : provider b 1 (Tls.delta j) = .ok mod
  obj : Image
  physical : Relr.Dynamic.Mixed.image (j.root b) = .ok obj
  valid : Published j b mod obj
  notes : Ibt.Notes j b

def library (j : Job) (b : ByteArray) : Except String (Library j b) := do
  let ⟨m,decoded⟩ ← Extended.witness (provider b 1 (Tls.delta j))
  let ⟨o,image⟩ ← Extended.witness (Relr.Dynamic.Mixed.image (j.root b))
  let ⟨valid⟩ ← Extended.require (Published j b m o) "different TLS provider exports"
  let ⟨notes⟩ ← Extended.require (Ibt.Notes j b) "different GNU properties"
  return ⟨m,decoded,o,image,valid,notes⟩

def shape (m : Module) : Template :=
  ⟨m.segment.filesz,m.segment.memsz,m.align,Relr.Store.read (bytes m.file) m.segment.offset m.segment.filesz⟩

def Extent (m : Module) (v : Template) :=
  m.segment.filesz = v.filesz ∧ m.segment.memsz = v.size ∧ m.align = v.align ∧
  Relr.Store.read (bytes m.file) m.segment.offset m.segment.filesz = v.data ∧
  v.filesz = v.data.length ∧ v.filesz ≤ v.size

instance (m v) : Decidable (Extent m v) := by unfold Extent; infer_instance

def Exported (m : Module) (o : Image) (e : Export) (off : Nat) :=
  lookup [m] e.name = some ⟨e.name,m.id,m.delta,off⟩ ∧
  ∃ i ∈ m.defs.indexed, i.2.name = e.name ∧ i.2.value = off ∧ o.size (i.1+1) = e.size

instance (m o e off) : Decidable (Exported m o e off) := by unfold Exported; infer_instance

variable {j : Job} {a b : ByteArray}

def Same (l : Library j a) (r : Library j b) (v : Template) (e : Export) :=
  e.kind = 6 ∧ 0 < e.size ∧
  ∃ d ∈ l.mod.defs, d.name = e.name ∧ d.value+e.size ≤ v.size ∧
    Exported l.mod l.obj e d.value ∧ Exported r.mod r.obj e d.value

instance (l : Library j a) (r : Library j b) (v e) : Decidable (Same l r v e) := by
  unfold Same
  infer_instance

structure Comparison (j : Job) (b : ByteArray) where
  reference : ByteArray
  linked : Tls.link j = .ok reference
  left : Library j reference
  right : Library j b
  block : Template
  first : Extent left.mod block
  second : Extent right.mod block
  same : ∀ e ∈ j.exports, Same left right block e

def compare (j : Job) (b : ByteArray) : Except String (Comparison j b) := do
  let ⟨ref,linked⟩ ← Extended.witness (Tls.link j)
  let l ← library j ref
  let r ← library j b
  let v := shape l.mod
  let ⟨lhs⟩ ← Extended.require (Extent l.mod v) "invalid reference template"
  let ⟨rhs⟩ ← Extended.require (Extent r.mod v) "different TLS provider layout or initialization"
  let ⟨same⟩ ← Extended.require (∀ e ∈ j.exports, Same l r v e) "different TLS export or offset"
  return ⟨ref,linked,l,r,v,lhs,rhs,same⟩

end LinkReference.Dynamic.RuntimeCompare.Leaf
