import LinkReferenceDynamicRuntimeCallbacks

/-! Compare a variant-II executable TLS template as the loader sees
it. A zero-filled suffix does not consume file bytes and can overlap
ordinary data in virtual coordinates. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (read)
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open TlsLocal (segment)

structure Template where
  filesz : Nat
  size : Nat
  align : Nat
  data : List Nat

def Template.delta (v : Template) := alignTo v.size v.align

def Template.init (v : Template) :=
  v.data ++ List.replicate (v.size-v.filesz) 0

def template (x : Subject) (b : ByteArray) : Template :=
  match x.layout.phdrs.find? (·.segment.kind == 7) with
  | none => ⟨0,0,1,[]⟩
  | some h => ⟨h.segment.filesz,h.segment.memsz,h.align,
      read (bytes b) h.segment.offset h.segment.filesz⟩

def Template.Installed (v : Template) (o : Image) (rs : List Record) :=
  let b := o.src.bytes
  let t := segment o
  if v.size = 0 then (o.dir.ss.any (·.kind == 7)) = false else
    TlsUse.Public.Template b o ∧ t.filesz = v.filesz ∧ t.memsz = v.size ∧
    number b (TlsUse.Public.header b o+48) 8 = v.align ∧
    t.filesz ≤ t.memsz ∧ t.memsz ≤ v.delta ∧ v.delta < 2^63 ∧
    Stable o rs t.vaddr t.filesz ∧ read (bytes b) t.offset t.filesz = v.data

instance (v : Template) (o rs) : Decidable (v.Installed o rs) := by
  unfold Template.Installed
  infer_instance

def Template.Correct (x : Subject) (v : Template) :=
  0 < v.align ∧ v.filesz ≤ v.size ∧ v.data.length = v.filesz ∧
  Libc.threadPointer x.layout = tlsBase x.layout.spots + v.delta ∧
  (v.size = 0 → x.tls.isEmpty = true)

instance (x v) : Decidable (Template.Correct x v) := by unfold Template.Correct; infer_instance

variable {x : Subject} {b : ByteArray}

structure Storage (a : Pair x b) where
  value : Template
  source : value = template x a.reference
  valid : value.Correct x
  reference : value.Installed a.left.obj a.left.rows
  other : value.Installed a.right.obj a.right.rows

def storage (a : Pair x b) : Except String (Storage a) := do
  let v := template x a.reference
  let ⟨valid⟩ ← Extended.require (v.Correct x) "inconsistent executable TLS plan"
  let ⟨left⟩ ← Extended.require (v.Installed a.left.obj a.left.rows) "invalid reference TLS template"
  let ⟨right⟩ ← Extended.require (v.Installed a.right.obj a.right.rows) "different executable TLS template"
  return ⟨v,rfl,valid,left,right⟩

end LinkReference.Dynamic.RuntimeCompare
