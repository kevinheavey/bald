import ArchState
import DynArchiveQueueMir

/-! The maximum that permits the conditional store must be the greatest
value that could be stored by a competing writer. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_table

namespace Relr.Dynamic.Archive.Extracted

def byte (d : Definition) : Nat := (Discriminant.read_discriminant d : Std.U8).val

theorem encoding : byte .None = 0 ∧ byte .Weak = 1 ∧ byte .Common = 2 ∧ byte .Real = 3 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem defined (d : Definition) : d.is_defined = ok (byte d != 0) := by
  cases d <;>
    simp [Definition.is_defined, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, Definition.Insts.CoreCmpPartialEqDefinition.eq,
      byte, Discriminant.read_discriminant, Definition.read_discriminant]

theorem greatest (d : Definition) :
    Queue.Mir.publish (byte d) (byte .Real) = byte .Real := by
  cases d <;> decide +kernel

#print axioms encoding
#print axioms defined
#print axioms greatest

end Relr.Dynamic.Archive.Extracted
