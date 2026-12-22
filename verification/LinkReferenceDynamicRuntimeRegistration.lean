import LinkReferenceDynamicRuntimeEdges

/-! Destructor registration can use a direct PC field, a GOT operand
or a global containing the handle. All refer to the same private
self-pointer. The relative relocation is required even after stripping. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Dynamic.Runtime (Record permission)

variable {x : Subject} {b : ByteArray}

def registrations (x : Subject) (n : Nat) :=
  x.job.fixups.locals.filter fun r =>
    r.label == Batch.Handle.label && r.addend == n &&
    !(r.source == Batch.Handle.label && r.offset == n)

def Registration (s : Scan x b) (ref : Bool) (p : Nat) (r : LocalPointer) :=
  ∃ l ∈ x.labels, l.kind = 1 ∧ l.label = r.source ∧ l.offset = r.offset ∧ l.size = 8 ∧
    ∃ q ∈ (position x s.obj s.syms ref l).toOption,
      q.address ≠ p ∧ permission s.obj q.address 8 2 = true ∧
      permission s.obj q.address 8 0 = false ∧ Record.mk q.address 8 0 p false ∈ s.rows

instance (s : Scan x b) (ref p r) : Decidable (Registration s ref p r) := by
  unfold Registration
  infer_instance

def Registered (s : Scan x b) (ref : Bool) (vs : List Visit) :=
  ∀ n ∈ x.handle, ∃ q ∈ (position x s.obj s.syms ref (handleLabel n)).toOption,
    PrivateHandle s.obj s.rows q.address ∧
    (∀ r ∈ registrations x n, Registration s ref q.address r) ∧
    ∀ d ∈ x.job.direct, Batch.Handle.selects n d = true →
      ∀ v ∈ vs, covers v.caller.label d.offset 4 = true →
        Target s.obj (v.caller.pc d.offset) q.address

instance (s : Scan x b) (ref vs) : Decidable (Registered s ref vs) := by
  unfold Registered
  infer_instance

end LinkReference.Dynamic.RuntimeCompare.Unwind
