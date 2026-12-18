import DynSelectMir
import ImportType

/-! Imported resolvers use the function type. Every other byte is preserved. -/
open Aeneas Aeneas.Std Result bald_dso_definitions
namespace Relr.Dynamic.Select.Extracted

theorem importType (s : DsoSym) :
    (do let k ← s.import_type
        ok k.val) = ok (Mir.importType s.sym_type.val) := by
  simp [DsoSym.import_type, bald_elf_types.STT_GNU_IFUNC, bald_elf_types.STT_FUNC,
    UScalar.eq_equiv, Mir.importType]
  split <;> simp_all

#print axioms importType
end Relr.Dynamic.Select.Extracted
