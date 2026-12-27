import SystemExampleRead

/-! Two different ET_REL files. Keep the entry point in a.o and change its
COMMON c to a one-byte global f in .data. In b.o, f is still in .text. -/
namespace LinkReference.Equivalence.DriverDuplicateRegular
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def first : ByteArray :=
  -- ELF64 symbol 2 starts at 0x1f0. Set info, section, value and size,
  -- then replace the one-character name at string-table offset 8.
  LinkShared.first |>.set! 0x1f4 0x11 |>.set! 0x1f6 2 |>.set! 0x1f7 0
    |>.set! 0x1f8 0 |>.set! 0x200 1 |>.set! 0x212 0x66

opaque packed : {b : ByteArray // b = first} := ⟨first,rfl⟩
def one : ByteArray := packed.1
attribute [cbv_opaque] one
open SystemExample (obj plain plain_is)
computed a0 : SystemLink.ObjectFile := obj (plain "a.o" first)
noncomputable def a : SystemLink.ObjectFile := {a0 with bytes := one}
theorem read_a : SystemLink.ObjectFile.read "a.o" first = .ok a := by
  refine (plain_is "a.o" first).trans ?_
  unfold a
  rw [show one = first from packed.2]
  kernel_rfl

end LinkReference.Equivalence.DriverDuplicateRegular
