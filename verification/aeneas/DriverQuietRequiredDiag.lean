import DriverQuietRequired
import DriverPositiveDiag

/-! Connect the two translations at the foreign required::check slot.
The policy treats Resolution and Diagnostics as opaque, so their types
can be the caller's actual types. All six arguments pass unchanged. -/
open Aeneas Aeneas.Std Result
namespace DriverQuietRequired
open bald_undefined_diagnose
open bald_resolve_types (Resolution)
open DriverPositiveDiag (EmptyRequired ready)

structure Policy (σ : Type) where
  world : σ

variable {σ : Type} [Foreign σ]

instance policyTypes : bald_dso_selection_policy.Foreign (Policy σ) := by
  constructor
  case type0 => exact bald_args_diagnostics.Diagnostics (σ := σ)
  case type18 => exact Resolution (σ := σ)
  all_goals exact Unit

/-- Keep every other diagnostic call, including undefined_errors. -/
abbrev install (base : Calls σ) (policy : @bald_dso_selection_policy.Calls (Policy σ) policyTypes) : Calls σ :=
  { base with function21 := @bald_dso_selection_policy.required.check (Policy σ) _ policy }

theorem installed (base : Calls σ) (policy : @bald_dso_selection_policy.Calls (Policy σ) policyTypes) :
    @EmptyRequired σ _ (install base policy) := by
  intro names res diag empty
  exact @check (Policy σ) _ policy Unit
    diagnose_live_undefined.closure.Insts.CoreOpsFunctionFnMutTupleShared4SliceU8Bool
    names res false () diag empty

open bald_dso_selection_policy.required (RequiredSymbols)

/-- resolution.rs:573 sets just this field of the diagnostic input
from early(). Keep the other fields arbitrary under the serial policy.
There is no hypothesis about the caller's previous require_defined. -/
theorem serial {ρ : Type} [f : bald_dso_selection_policy.Foreign ρ] [c : bald_dso_selection_policy.Calls ρ]
    (elf : bald_dso_selection_policy.bald_args_elf.ElfArgs (σ := ρ))
    (dsos : Slice (bald_dso_selection_policy.bald_dynamic.SharedObject (σ := ρ)))
    (empty : elf.dynamic.require_defined.val = [])
    (base : Calls σ) (policy : @bald_dso_selection_policy.Calls (Policy σ) policyTypes)
    (diag : bald_args_diagnostics.Diagnostics (σ := σ))
    (res : Resolution (σ := σ)) (inputs : UndefinedDiagnosticInputs (σ := σ))
    (gnu : inputs.ld_lld = false) (fixed : inputs.pic = false) (exe : inputs.shared = false)
    (tables : ready res = true) :
    ((@RequiredSymbols.new ρ f c elf dsos >>= @RequiredSymbols.early ρ f) >>= fun names =>
      @diagnose_live_undefined σ _ (install base policy) .alone diag res
        { inputs with require_defined := names }) =
      ok (.Ok (),res,fun later => { res with file_globals := later.file_globals }) := by
  rw [(@early ρ f c elf dsos empty).2]
  simp only [bind_tc_ok]
  exact @DriverPositiveDiag.serial σ _ (install base policy) (installed base policy) diag res
    { inputs with require_defined := Slice.new String } gnu fixed exe rfl tables

#print axioms installed
#print axioms serial
end DriverQuietRequired
