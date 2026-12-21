import LinkReferenceDynamicRuntimeEntry

/-! A non-preemptible function reference in a TLS caller can lose its
GOT indirection. Associate the field with the input definition before
accepting either the indirect operand or the x86-64 relaxation. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (read)
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open TlsCompare (initial)

def fixedCode (x : Subject) :=
  x.job.fixups.fixed.filter (fun r => r.anchor.label == ".text" &&
    (r.operand.branch || match r.operand with | .load .. => true | _ => false))

def extent (r : FixedAccess) := (r.offset-r.operand.opcode.length,r.offset+4)

def Relaxed (o : Image) (p addr : Nat) : GotOperand → Prop
  | .call => read (initial o) (p-2) 2 = [0x67,0xe8] ∧ Target o p addr
  | .jump => peek 1 (initial o) (p-2) = 0xe9 ∧ Target o (p-1) addr ∧
    peek 1 (initial o) (p+3) = 0x90
  | .load rex modrm => read (initial o) (p-3) 3 = [rex,0x8d,modrm] ∧ Target o p addr
  | _ => False

instance (o p addr op) : Decidable (Relaxed o p addr op) := by
  cases op <;> unfold Relaxed <;> infer_instance

def Fixed (x : Subject) (o : Image) (rs : List Record) (ref : Bool) (f : Position)
    (r : FixedAccess) :=
  let p := f.pc r.offset
  let op := r.operand.opcode
  let slot := dest o p
  r.offset ≥ op.length ∧
  ∃ l ∈ x.labels, l.offset = r.anchor.offset ∧
    ∃ q ∈ (position x o (symbols o) ref l).toOption, q.Valid x o rs ref ∧
      ((read (initial o) (p-op.length) op.length = op ∧ Target o p slot ∧
        Record.mk slot 8 0 q.address false ∈ rs) ∨ Relaxed o p q.address r.operand)

instance (x o rs ref f r) : Decidable (Fixed x o rs ref f r) := by
  unfold Fixed
  infer_instance

end LinkReference.Dynamic.RuntimeCompare
