import DriverDriveRefusalText

namespace LinkReference.Equivalence.DriverDriveRefusal
open Aeneas.Control Data Control_bald_elf_driver

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def matching := "the assignment to `x`: undefined symbol `g` in a script expression"

theorem quoteCases :
    symbol matching = some ['g'] ∧
    quoted matching Control_DriveRefusal.assignment = some ['x'] ∧
    symbol "undefined symbol `` in a script expression" = some [] ∧
    symbol "undefined symbol g` in a script expression" = none ∧
    symbol "undefined symbol `g` in a script expression!" = none := by decide +kernel

/-- With a small readable script instead of an object the continue
certificate must fail. No assertion about the result of uses. -/
theorem admitsText : (candidate (some "x = g;".toUTF8)).isSome = true ∧
    skipPath data_fn_locate true = false ∧ lastPath data_fn_locate true = false :=
  by decide +kernel

/-- Remove the negation of contains without touching the argument or
successor. A second mutation returns a different local on the late exit. -/
private def inverted := data_fn_readScript.withRow 10
  [⟨"_16", .use (.move "_17" .bool)⟩,
   ⟨"_23", .use (.move "_6" .other)⟩,
   ⟨"_0", .call "core::bool::{bool}::then_some" [.move "_16" .bool,.move "_23" .other]⟩]

theorem rejectMutations : checkZero inverted = false ∧
    lastPath (data_fn_locate.withRow 48 [⟨"_0", .use (.move "_4" .other)⟩]) false = false :=
  by decide +kernel

#print axioms quoteCases
#print axioms admitsText
#print axioms rejectMutations
end LinkReference.Equivalence.DriverDriveRefusal
