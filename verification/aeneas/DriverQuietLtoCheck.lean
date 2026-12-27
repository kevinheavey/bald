import ElfLtoDiagnostics

/-! The actual first return of bald_elf_lto_diagnostics::check. In
particular no hypothesis on policy, name lookup, or file access. -/
open Aeneas Aeneas.Std Result
namespace bald_elf_lto_diagnostics.DriverQuietLto
variable {σ : Type} [Foreign σ] [Calls σ]

theorem emptyNames (diag) (resolution : bald_resolve_types.Resolution (σ := σ))
    (files) (names : Slice (bald_script_name.Name (σ := σ))) (discarded) (policy)
    (empty : names.val = []) :
    check diag resolution files names discarded policy = ok (.Ok ()) := by
  have first : core.slice.Slice.is_empty names = ok true := by
    simp [core.slice.Slice.is_empty,Slice.length,empty]
  simp only [check,first,bind_ok,ite_true]

#print axioms emptyNames
end bald_elf_lto_diagnostics.DriverQuietLto
