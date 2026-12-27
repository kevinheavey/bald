import DriverBinderQuietControl
import DriverResolutionState

/-! Specialize the two mutable calls in the WithoutGc finish closure.
The capture of _73 in _174.2 and of _9 in _174.4 is checked by
DriverResolutionState.captured. DriverResolutionState.diagnosis pins
the copies from those same sources into UndefinedDiagnosticInputs. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverBinderQuiet
open bald_resolve_types (Resolution)
open DriverResolutionState DriverPositiveDiag
open Aeneas.Control Control_bald_elf_finish_resolution
variable {σ : Type} [Foreign σ]

/-- The first borrow of _28 is passed as argument 2. The second is
argument 1. Its other borrow is the symbol slice from capture 3, which
need not be empty. The intervening filter and emptiness check do not
receive _28 on the route in finishReached and finishVariants. -/
theorem loans :
    (instructions fn_bind.toList 55).take 4 =
      [.assign "_110" "copy (*(*_1)._2)",.assign "_112" "&mut _28",
       .assign "_111" "&two-phase-mut (*_112)",.assign "_113" "copy (*(*_1)._4).relocatable"] ∧
    (instructions fn_bind.toList 78).take 3 =
      [.assign "_186" "&mut _28",.assign "_185" "&two-phase-mut (*_186)",
       .assign "_190" "&(*(*_1)._3)"] ∧
    (instructions fn_bind.toList 79).take 2 =
      [.assign "_187" "&(*_188) with_metadata(read _188.metadata)",
       .assign "_191" "copy (*(*_1)._4).symbols.ld_lld"] := by
  rw [postBind.1,postBind.2.2.2.1,postBind.2.2.2.2.1]
  exact ⟨rfl,rfl,rfl⟩

/-- BinderCalls is total. Preserve the supplied continuations for
uninterpreted paths, including paths that can edit globals. -/
def specialize (inputs : UndefinedDiagnosticInputs (σ := σ)) (pred : Predicate σ)
    (rest : BinderCalls σ) : BinderCalls σ :=
  { rest with
    default_bounds := fun r => match bounds inputs.script pred inputs.relocatable r with
      | some (_,out) => out
      | none => rest.default_bounds r
    apply_common_provides := fun r => match provides inputs.ld_lld r with
      | some (_,out) => out
      | none => rest.apply_common_provides r }

theorem default_bounds (inputs : UndefinedDiagnosticInputs (σ := σ)) (pred : Predicate σ)
    (rest : BinderCalls σ) (r : Resolution (σ := σ)) (script : inputs.script = none) :
    (specialize inputs pred rest).default_bounds r = r := by
  simp only [specialize,script]
  cases inputs.relocatable <;> simp only [noScript,relocatable]

theorem apply_common_provides (inputs : UndefinedDiagnosticInputs (σ := σ)) (pred : Predicate σ)
    (rest : BinderCalls σ) (r : Resolution (σ := σ))
    (gnuMode : inputs.ld_lld = false) (noCommon : r.has_common = false) :
    (specialize inputs pred rest).apply_common_provides r = r := by
  simp [specialize,gnuMode,gnu,noCommon]

/-- Use the common flag of the state returned from bb55 at bb79.
The result reaches install unchanged even when install itself writes. -/
theorem throughProvides (inputs : UndefinedDiagnosticInputs (σ := σ)) (pred : Predicate σ)
    (rest : BinderCalls σ) (r : Resolution (σ := σ))
    (gnuMode : inputs.ld_lld = false) (script : inputs.script = none)
    (noCommon : r.has_common = false) :
    finishState (specialize inputs pred rest) r = some (rest.install r) := by
  let calls := specialize inputs pred rest
  have first := default_bounds inputs pred rest r script
  have flag : (calls.default_bounds r).has_common = false :=
    (congrArg (fun x => x.has_common) first).trans noCommon
  have second := apply_common_provides inputs pred rest (calls.default_bounds r) gnuMode flag
  unfold finishState
  rw [finishSites]
  change some (calls.install (calls.apply_common_provides (calls.default_bounds r))) = _
  rw [second,show calls.default_bounds r = r from first]
  rfl

theorem finishResult (inputs : UndefinedDiagnosticInputs (σ := σ)) (pred : Predicate σ)
    (rest : BinderCalls σ) (r : Resolution (σ := σ))
    (gnuMode : inputs.ld_lld = false) (script : inputs.script = none)
    (noCommon : r.has_common = false) (install : rest.install r = r) :
    finishState (specialize inputs pred rest) r = some r :=
  DriverResolutionState.finishResult _ _ (default_bounds inputs pred rest r script)
    (apply_common_provides inputs pred rest r gnuMode noCommon) install

variable [Calls σ]

theorem ordinary_resolution_preserved
    (allocate print : Bool) (pred : Predicate σ) (rest : BinderCalls σ) (calls : ProjectedCalls σ)
    (inputs : UndefinedDiagnosticInputs (σ := σ))
    (bound aliased restored : Resolution (σ := σ))
    (noCommon : bound.has_common = false)
    (tables : ready bound = true)
    (install : rest.install bound = bound)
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
    fromBinder allocate print (specialize inputs pred rest) calls inputs bound = some restored ∧
    Writes OrdinaryWrite bound restored ∧ restored.has_common = false ∧
    ready restored = true ∧
    diagnose_live_undefined .alone diagnostics restored inputs =
      ok (.Ok (),restored,fun later => { restored with file_globals := later.file_globals }) := by
  exact DriverResolutionState.ordinary_resolution_preserved allocate print
    (specialize inputs pred rest) calls inputs bound aliased restored noCommon tables
    (default_bounds inputs pred rest bound script)
    (apply_common_provides inputs pred rest bound gnu noCommon)
    install aliasCall aliases common referenceCall references dynamic lto required diagnostics
    gnu fixed exe script gc empty

#print axioms loans
#print axioms default_bounds
#print axioms apply_common_provides
#print axioms throughProvides
#print axioms finishResult
#print axioms ordinary_resolution_preserved
end bald_undefined_diagnose.DriverBinderQuiet
