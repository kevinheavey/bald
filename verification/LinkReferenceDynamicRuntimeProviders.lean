import LinkReferenceDynamicRuntimeTls

/-! Identify a TLS provider by the definition the loader selects, its
extent, and the bytes used for a new thread. Module numbers, TP offsets,
program-header locations and dynamic symbol indices can differ. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Dynamic.Tls (Module lookup)
open Relr.Dynamic.Mixed (Image)
open Relr.Store (read)

structure Variable where
  name : Name
  owner : Name
  offset : Nat
  size : Nat
  blockSize : Nat
  align : Nat
  data : List Nat
  deriving DecidableEq

def describe (m : Module) (name : Name) : Except String Variable := do
  let o ← Relr.Dynamic.Mixed.image ⟨m.file,0,none⟩
  let [(i,d)] := o.raw.indexed.filter fun p => p.2.name == name && p.2.shndx != 0
    | throw "missing or ambiguous TLS provider symbol"
  let size := o.size i
  let h := m.segment
  need (d.info == 0x16 && d.visibility == 0 && m.defs.contains d &&
    o.ver.entries[i]? == some none && size > 0 && d.value+size ≤ h.memsz &&
    h.filesz ≤ h.memsz && h.offset+h.filesz ≤ m.file.size) "invalid TLS provider extent"
  return ⟨name,m.name,d.value,size,h.memsz,m.align,read (bytes m.file) h.offset h.filesz⟩

def select (ms : List Module) (name : Name) : Except String Variable := do
  let some w := lookup ms name | throw "missing TLS provider"
  let some m := ms.find? (·.id == w.id) | throw "unknown TLS module"
  describe m name

def Variable.Won (k : Variable) (ms : List Module) :=
  ∃ m ∈ ms, m.name = k.owner ∧ (describe m k.name).toOption = some k ∧
    m.align = k.align ∧ m.segment.memsz = k.blockSize ∧
    m.segment.filesz = k.data.length ∧
    read (bytes m.file) m.segment.offset m.segment.filesz = k.data ∧
    k.data.length ≤ k.blockSize ∧ 0 < k.size ∧ k.offset+k.size ≤ k.blockSize ∧
    lookup ms k.name = some ⟨k.name,m.id,m.delta,k.offset⟩ ∧
    ∃ d ∈ m.defs, d.name = k.name ∧ d.value = k.offset

instance (k : Variable) (ms) : Decidable (k.Won ms) := by
  unfold Variable.Won
  infer_instance

def Modules (x : Subject) (keys : List Variable) (ms : List Module) :=
  ms.map (·.name) = x.modules.map (·.name) ∧
  (ms.map (·.id)).Nodup ∧ (∀ m ∈ ms, TlsUse.Runtime.Supplied m) ∧
  ∀ k ∈ keys, k.Won ms

instance (x keys ms) : Decidable (Modules x keys ms) := by unfold Modules; infer_instance

def providers (x : Subject) (libs : List ByteArray) : Except String (List Module) := do
  if libs.isEmpty then return x.modules
  let ds ← TlsUse.inventory x.job.soname libs
  need (ds.direct == x.job.needed.filter (!x.system ·)) "different runtime dependency order"
  return ds.modules

def variables (x : Subject) := (TlsUse.names x.imports).mapM (select x.modules)

end LinkReference.Dynamic.RuntimeCompare
