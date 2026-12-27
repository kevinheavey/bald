import DriverDuplicateRegularObject
import DriverGnuDomain

/-! Same raw command and files as the duplicate example except for STB_WEAK
in symbol 2 of a.o. Keep the object type, section and spelling of f. -/
namespace LinkReference.Equivalence.DriverAuditRefusal.Weak
open LinkReference CoreLink LinkEvaluate
open SystemExample (obj plain plain_is)
open LinkShared (second)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def first := DriverDuplicateRegular.first.set! 0x1f4 0x21

theorem changed : DriverDuplicateRegular.first[0x1f4]? = some 0x11 ∧
    first[0x1f4]? = some 0x21 := by decide +kernel

theorem small_a : DriverGnuDomain.regular first = true := by decide +kernel
theorem small_b : DriverGnuDomain.regular second = true := by decide +kernel

opaque packed : {b : ByteArray // b = first} := ⟨first,rfl⟩
def one : ByteArray := packed.1
attribute [cbv_opaque] one
computed a0 : SystemLink.ObjectFile := obj (plain "a.o" first)
noncomputable def a : SystemLink.ObjectFile := {a0 with bytes := one}

theorem read_a : SystemLink.ObjectFile.read "a.o" first = .ok a := by
  refine (plain_is "a.o" first).trans ?_
  unfold a
  rw [show one = first from packed.2]
  kernel_rfl

#print axioms changed
#print axioms read_a
end LinkReference.Equivalence.DriverAuditRefusal.Weak
