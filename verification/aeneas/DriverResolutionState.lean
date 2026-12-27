import DriverResolutionStateBinder

/-! Project the successful MIR calls onto the actual diagnosis state.
Option here records normal success, with the returned mutable argument.
In particular the Unit result in LinkRoutes carries no evidence of the
state supplied to diagnosis. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverResolutionState
open bald_resolve_types (Resolution)
open DriverPositiveDiag
variable {σ : Type} [Foreign σ]

/-- Partial applications at the sites in run. The inputs supply the
files, discard masks and policy shared with diagnosis. Par is alone,
diagnostics and noinhibit_exec are fixed, and the LTO names are empty.
Keep the nested script option explicit: the outer None skips checking
excluded sections altogether. The shared LTO check has no writeback. -/
structure ProjectedCalls (σ : Type) [Foreign σ] where
  discarded_alias_values : UndefinedDiagnosticInputs (σ := σ) →
    Resolution (σ := σ) → Option (Resolution (σ := σ))
  discard_common : UndefinedDiagnosticInputs (σ := σ) →
    Resolution (σ := σ) → Option (Resolution (σ := σ))
  check_script_discarded_references : UndefinedDiagnosticInputs (σ := σ) →
    Bool → Option (Option (bald_script_sections.Sections (σ := σ))) →
    Resolution (σ := σ) → Option (Resolution (σ := σ))
  bind : UndefinedDiagnosticInputs (σ := σ) →
    Resolution (σ := σ) → Option (Resolution (σ := σ))
  check : UndefinedDiagnosticInputs (σ := σ) → Option (Slice (Option (alloc.vec.Vec Bool))) →
    Resolution (σ := σ) → Option Unit

/-- Fold the call labels emitted by the control projection. Only a final
diagnosis site exposes the current state. Errors stop the fold. -/
def atDiagnosis (calls : ProjectedCalls σ) (inputs : UndefinedDiagnosticInputs (σ := σ)) :
    List Site → Resolution (σ := σ) → Option (Resolution (σ := σ))
  | [.diagnose], r => some r
  | .aliases :: rest, r => calls.discarded_alias_values inputs r >>= atDiagnosis calls inputs rest
  | .common :: rest, r => calls.discard_common inputs r >>= atDiagnosis calls inputs rest
  | .references :: rest, r => calls.check_script_discarded_references inputs
      (inputs.shared && !inputs.no_undefined)
      (if !inputs.relocatable || !inputs.ld_lld then some inputs.script else none) r >>= atDiagnosis calls inputs rest
  | .dynamic :: rest, r => calls.bind inputs r >>= atDiagnosis calls inputs rest
  | .lto :: rest, r => calls.check inputs
      (if inputs.gc_sections then some inputs.discarded else none) r >>= fun _ => atDiagnosis calls inputs rest r
  | _, _ => none

/-- This part starts with the closure result and applies even when there
is a strong undefined use. Neither readiness nor diagnosis is assumed. -/
theorem afterFinish
    (allocate print : Bool) (calls : ProjectedCalls σ)
    (inputs : UndefinedDiagnosticInputs (σ := σ))
    (bound aliased restored : Resolution (σ := σ))
    (noCommon : bound.has_common = false)
    (aliasCall : calls.discarded_alias_values inputs bound = some aliased)
    (aliases : Writes AliasWrite bound aliased)
    (common : allocate = true → calls.discard_common inputs aliased = some aliased)
    (referenceCall : calls.check_script_discarded_references inputs false (some none) aliased = some restored)
    (references : Writes RestoreWrite aliased restored)
    (dynamic : calls.bind inputs restored = some restored)
    (lto : calls.check inputs none restored = some ())
    (gnu : inputs.ld_lld = false) (exe : inputs.shared = false)
    (script : inputs.script = none) (gc : inputs.gc_sections = false) :
    (route allocate print).bind (fun sites => atDiagnosis calls inputs sites bound) = some restored ∧
    Writes OrdinaryWrite bound restored ∧ restored.has_common = false := by
  have writes := compose aliases references
  have same : restored.has_common = bound.has_common :=
    congrArg (fun r => r.has_common) writes.rest
  refine ⟨?_,writes,same.trans noCommon⟩
  rw [ordinary_route]
  cases allocate
  · simp [atDiagnosis,exe,gnu,script,gc,aliasCall,referenceCall,dynamic,lto]
  · simp [atDiagnosis,exe,gnu,script,gc,aliasCall,common rfl,referenceCall,dynamic,lto]

def fromBinder (allocate print : Bool) (finish : BinderCalls σ) (calls : ProjectedCalls σ)
    (inputs : UndefinedDiagnosticInputs (σ := σ)) (bound : Resolution (σ := σ)) :=
  (finishState finish bound).bind fun initial =>
    (route allocate print).bind fun sites => atDiagnosis calls inputs sites initial

variable [Calls σ]

/-- Start at resolve_finish on the direct static path in finishPath and
path. Each callee obligation is local to its actual incoming state.
The first three are the no-script bounds call, no-COMMON provides call
and empty rejected list. Allocation still calls discard_common when
enabled. The reference check sees Some(None) and can restore section
winners. Dynamic binding is an identity obligation for x86-64. -/
theorem ordinary_resolution_preserved
    (allocate print : Bool) (finish : BinderCalls σ) (calls : ProjectedCalls σ)
    (inputs : UndefinedDiagnosticInputs (σ := σ))
    (bound aliased restored : Resolution (σ := σ))
    (noCommon : bound.has_common = false)
    (tables : ready bound = true)
    (bounds : finish.default_bounds bound = bound)
    (provides : finish.apply_common_provides bound = bound)
    (install : finish.install bound = bound)
    (aliasCall : calls.discarded_alias_values inputs bound = some aliased)
    (aliases : Writes AliasWrite bound aliased)
    (common : allocate = true → calls.discard_common inputs aliased = some aliased)
    (referenceCall : calls.check_script_discarded_references inputs false (some none) aliased = some restored)
    (references : Writes RestoreWrite aliased restored)
    (dynamic : calls.bind inputs restored = some restored)
    (lto : calls.check inputs none restored = some ())
    (required : EmptyRequired σ) (diagnostics)
    (gnu : inputs.ld_lld = false) (fixed : inputs.pic = false) (exe : inputs.shared = false)
    (script : inputs.script = none) (gc : inputs.gc_sections = false)
    (empty : inputs.require_defined.val = []) :
    fromBinder allocate print finish calls inputs bound = some restored ∧
    Writes OrdinaryWrite bound restored ∧ restored.has_common = false ∧
    ready restored = true ∧
    diagnose_live_undefined .alone diagnostics restored inputs =
      ok (.Ok (),restored,fun later => { restored with file_globals := later.file_globals }) := by
  obtain ⟨arrived,writes,commonFlag⟩ := afterFinish allocate print calls inputs bound
    aliased restored noCommon aliasCall aliases common referenceCall references dynamic lto
    gnu exe script gc
  have clear := transport writes tables
  refine ⟨?_,writes,commonFlag,clear,
    serial required diagnostics restored inputs gnu fixed exe empty clear⟩
  exact Option.bind_eq_some_iff.mpr ⟨bound,finishResult finish bound bounds provides install,arrived⟩

#print axioms afterFinish
#print axioms ordinary_resolution_preserved
end bald_undefined_diagnose.DriverResolutionState
