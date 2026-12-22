import LinkReferenceDynamicRuntimeOperands

/-! A placed caller must preserve the fixed instruction bytes, local
function references and external RTTI operands around its TLS uses. -/
namespace LinkReference.Dynamic.RuntimeCompare
open TlsCompare (initial)

def Caller {x : Subject} {b : ByteArray} (s : Scan x b) (ref : Bool) (p : Position) :=
  p.Valid x s.obj s.rows ref s.syms ∧ Body x p (initial s.obj) ∧
  (∀ r ∈ fixedCode x, covers p.label (extent r).1 ((extent r).2-(extent r).1) = true →
    Fixed x s.obj s.rows ref p r s.syms) ∧
  (∀ u ∈ typeUses x, covers p.label u.offset 4 = true →
    covers p.label (u.offset-u.encoding.length) (u.encoding.length+4) = true ∧
      u.Installed s.obj s.rows p) ∧
  Application.Operands x s.obj s.rows p

instance {x : Subject} {b : ByteArray} (s : Scan x b) (ref p) : Decidable (Caller s ref p) := by
  unfold Caller
  infer_instance

end LinkReference.Dynamic.RuntimeCompare
