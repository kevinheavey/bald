import LinkReferenceDynamicRuntimeRelax

/-! Inspect the local TLS accesses in a fresh reference link and an
independent PIE. A retained TPOFF64 must belong to an actual access. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Dynamic.Runtime (Record)

def tlsRow (r : Record) := [16,17,18,36].contains r.kind

def Operand.uses (slot : Nat) : Operand → Bool
  | .got _ dest => slot == dest
  | _ => false

variable {x : Subject} {b : ByteArray} {v : Template} {ref : Bool}

def Accounted {s : Scan x b} (c : Locals s v ref) (r : Record) :=
  r.kind = 18 ∧ r.addend = 0 ∧ r.plt = false ∧
  (∃ d ∈ s.obj.raw[r.index]?, LocalSymbol v s.obj r.index d) ∧
  c.hits.any (fun p => p.2.op.uses r.offset) = true

instance {s : Scan x b} (c : Locals s v ref) (r) : Decidable (Accounted c r) := by
  unfold Accounted
  infer_instance

structure LocalPair (x : Subject) (b : ByteArray) extends Pair x b where
  block : Storage toPair
  first : Locals left block.value true
  second : Locals right block.value false

def localPair (x : Subject) (b : ByteArray) : Except String (LocalPair x b) := do
  let a ← pair x b
  let z ← storage a
  return ⟨a,z,← locals a.left z.value true,← locals a.right z.value false⟩

structure Comparison (x : Subject) (b : ByteArray) extends LocalPair x b where
  regular : x.tls.isEmpty = false ∧ x.imports.isEmpty = true
  referenceRows : ∀ r ∈ left.rows, tlsRow r = true → Accounted first r
  otherRows : ∀ r ∈ right.rows, tlsRow r = true → Accounted second r

def compareTls (x : Subject) (b : ByteArray) : Except String (Comparison x b) := do
  let ⟨ok⟩ ← Extended.require (x.tls.isEmpty = false ∧ x.imports.isEmpty = true)
    "expected local executable TLS accesses"
  let p ← localPair x b
  let ⟨l⟩ ← Extended.require (∀ r ∈ p.left.rows, tlsRow r = true → Accounted p.first r)
    "unexpected reference TLS request"
  let ⟨r⟩ ← Extended.require (∀ r ∈ p.right.rows, tlsRow r = true → Accounted p.second r)
    "unexpected candidate TLS request"
  return ⟨p,ok,l,r⟩

end LinkReference.Dynamic.RuntimeCompare
