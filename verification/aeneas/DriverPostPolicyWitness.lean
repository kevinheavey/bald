import DriverPostPolicyBridge
import DriverPostPolicyCases

/-! A concrete translated LinkArgs witness with nonempty tables. Both
partial-link checks fail in this instantiation. -/
namespace DriverPostPolicy
open Aeneas Aeneas.Std Result bald_elf_partial_policy DriverPostPolicyCases
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem witness :
    ∃ a : bald_args_elf.LinkArgs (σ := Unit), Projects a ∧
      validate a names (Slice.from [] (by simp)) .X86_64 = ok (.Ok ()) ∧
      ∃ next, afterStores names (.from [Slice.from [65#u8] (by simp; scalar_tac)] (by simp; scalar_tac))
          (.from [] (by simp)) = some next ∧
        next.globals.val = [()] ∧ next.file_globals.val.map (·.val) = [[()]] ∧
        next.lazy_definitions.val.map (·.val) = [[65#u8]] ∧ next.lazy_default_versions.val = [] := by
  obtain ⟨a,h,_⟩ := inhabited seed
  have k := (selectors h).2.1
  refine ⟨a,h,validateFinal a _ _ _ (by rw [k]; intro eq; cases eq),?_⟩
  unfold afterStores
  rw [installed]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem refusePartial : accepts .Relocatable = false ∧ accepts .Executable = true := by
  have refuses (a : bald_args_elf.LinkArgs (σ := Unit)) : format.validate a .X86_64 = ok (.Err ()) := rfl
  simp [accepts, validate, bald_args_elf.OutputKind.is_relocatable, refuses, Result.match.ok,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

#print axioms witness
#print axioms refusePartial
end DriverPostPolicy
