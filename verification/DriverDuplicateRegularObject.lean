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
-- Check the whole decoded object once. The edits leave the section
-- layout unchanged and replace the COMMON symbol with a definition in .data.
abbrev a0 : SystemLink.ObjectFile :=
  {SystemExample.a0 with symbols :=
    #[⟨"",0,0,0,.undefined,0,0,0⟩,⟨"_start",1,0,0,.inside 1,0,0,0⟩,⟨"f",1,1,0,.inside 2,0,1,0⟩]}

private theorem plain_a : plain "a.o" first = .ok {a0 with bytes := first} := by kernel_rfl
theorem a0_is : obj (plain "a.o" first) = a0 := congrArg obj plain_a
noncomputable def a : SystemLink.ObjectFile := {a0 with bytes := one}
theorem read_a : SystemLink.ObjectFile.read "a.o" first = .ok a := by
  refine (plain_is "a.o" first).trans ?_
  unfold a
  rw [show one = first from packed.2]
  exact plain_a

end LinkReference.Equivalence.DriverDuplicateRegular
