import LinkReferenceDynamicRuntimeData

/-! A non-preemptible function or data reference can lose its
GOT indirection. Associate the field with the input definition before
accepting either the indirect operand or the x86-64 relaxation. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (read)
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open TlsCompare (initial)

def Relaxed (o : Image) (p addr : Nat) : GotOperand → Prop
  | .call => read (initial o) (p-2) 2 = [0x67,0xe8] ∧ Target o p addr
  | .jump => peek 1 (initial o) (p-2) = 0xe9 ∧ Target o (p-1) addr ∧
    peek 1 (initial o) (p+3) = 0x90
  | .load rex modrm => read (initial o) (p-3) 3 = [rex,0x8d,modrm] ∧ Target o p addr
  | _ => False

instance (o p addr op) : Decidable (Relaxed o p addr op) := by
  cases op <;> unfold Relaxed <;> infer_instance

def PrivateHandle (o : Image) (rs : List Record) (p : Nat) :=
  p % 8 = 0 ∧ (o.raw.all (·.name != Batch.Handle.name)) = true ∧
  Relr.Dynamic.Runtime.permission o p 8 2 = true ∧ Relr.Dynamic.Runtime.permission o p 8 0 = false ∧
  Record.mk p 8 0 p false ∈ rs

instance (o rs p) : Decidable (PrivateHandle o rs p) := by unfold PrivateHandle; infer_instance

def Located (q : Position) (x : Subject) (o : Image) (rs : List Record) (ref : Bool)
    (syms : List Objects.Symbol := symbols o) :=
  if q.label.label = ".text" then q.Valid x o rs ref syms
  else if q.label.label ≠ ".data.rel.ro" then DataObject q x o rs ref syms
  else if q.label.name = Batch.Handle.name then PrivateHandle o rs q.address
  else q.label.kind = 1 ∧
    Relr.Dynamic.Runtime.permission o q.address q.label.size 2 = true ∧
    Relr.Dynamic.Runtime.permission o q.address q.label.size 0 = false

instance (q x o rs ref syms) : Decidable (Located q x o rs ref syms) := by unfold Located; infer_instance

def anchors (x : Subject) (r : FixedAccess) :=
  if pointsToHandle x r.anchor then [handleLabel r.anchor.offset] else
  x.labels.filter fun l => l.kind != 3 && l.label == r.anchor.label && l.offset == r.anchor.offset

def Fixed (x : Subject) (o : Image) (rs : List Record) (ref : Bool) (f : Position)
    (r : FixedAccess) (syms : List Objects.Symbol) :=
  let p := f.pc r.offset
  let op := r.operand.opcode
  let slot := dest o p
  r.offset ≥ op.length ∧
  ∃ l ∈ anchors x r,
    ∃ q ∈ (position x o syms ref l).toOption, q.label = l ∧ Located q x o rs ref syms ∧
      ((read (initial o) (p-op.length) op.length = op ∧ Target o p slot ∧
        Record.mk slot 8 0 q.address false ∈ rs) ∨ Relaxed o p q.address r.operand)

instance (x o rs ref f r syms) : Decidable (Fixed x o rs ref f r syms) := by
  unfold Fixed
  infer_instance

end LinkReference.Dynamic.RuntimeCompare
