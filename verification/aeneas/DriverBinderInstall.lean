import DriverBinderInstallCaller
import DriverResolutionState

/-! Specialize the install field of the existing BinderCalls to the
successful projection of the reached body. No installation function is
an input. Both other binder operations are left to their own proofs. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverBinderInstall
open DriverResolutionState DriverPositiveDiag
open bald_resolve_types (Resolution)
open bald_script_sections (Sections)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-- Operations at bind blocks 20, 21 and 22. The closure environments
are already supplied. Neither callback is evaluated for absent layout. -/
def rejected {S : Type} (layout : Option S) (keep : S → Result Bool)
    (capture : S → Result Names) : Result Names := do
  let filtered ← core.option.Option.filter ⟨fun _ => keep⟩ layout ()
  let mapped ← core.option.Option.map ⟨fun _ => capture⟩ filtered ()
  core.option.Option.unwrap_or_default ⟨alloc.vec.Vec.Insts.CoreDefaultDefault.default Item⟩ mapped

theorem absent {S : Type} (keep : S → Result Bool) (capture : S → Result Names) :
    rejected none keep capture = ok (alloc.vec.Vec.new Item) := by
  simp [rejected,core.option.Option.filter,core.option.Option.unwrap_or_default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default]

/-- Start one step earlier at run block 46. Frozen::deref, the dropped
test and capture may all fail on real scripts. None is sufficient. -/
theorem sourceNone {F S : Type} (d : core.ops.deref.Deref F S)
    (keep : S → Result Bool) (capture : S → Result Names) :
    (do let layout ← core.option.Option.as_deref d none
        rejected layout keep capture) = ok (alloc.vec.Vec.new Item) := by
  simp [core.option.Option.as_deref,absent]

variable {σ : Type} [Foreign σ]
  (eh : Bool) (inputs : UndefinedDiagnosticInputs (σ := σ))
  (script : inputs.script = none)
  (keep : Sections (σ := σ) → Result Bool) (capture : Sections (σ := σ) → Result Names)

/-- _73 is both the layout captured as field 2 and the value supplied
to diagnostics. Dispatch by the invocation in the projected trace.
Missing body, abort and an unhandled path have no writeback. -/
def writeback (bound : Resolution (σ := σ)) : Option (Resolution (σ := σ)) := do
  let p ← callee eh
  match (rejected inputs.script keep capture).match with
  | .ok names =>
    match (execute p names bound).match with
    | .ok result => result
    | _ => none
  | _ => none

include script in
theorem returned (bound : Resolution (σ := σ)) :
    writeback eh inputs keep capture bound = some bound := by
  simp only [writeback,linked,Option.bind_eq_bind,Option.bind_some,Result.match.ok,script,absent,emptyBody]

/-- Use the computed output of the partial operation. The proof passed
to get excludes failed projections. There is no default resolution. -/
def binder (bounds provides : Resolution (σ := σ) → Resolution (σ := σ)) :
    BinderCalls σ where
  default_bounds := bounds
  apply_common_provides := provides
  install := fun bound =>
    (writeback eh inputs keep capture bound).get (by rw [returned eh inputs script]; rfl)

theorem install (bounds provides : Resolution (σ := σ) → Resolution (σ := σ))
    (bound : Resolution (σ := σ)) :
    (binder eh inputs script keep capture bounds provides).install bound = bound := by
  simp [binder,returned eh inputs script]

/-- End-to-end evidence at this call. Start at the absent resolve.script
with any implementation of Frozen::deref. The names passed to the
selected body are exactly the Vec produced at _19. The same layout is
the diagnostic field (run blocks 483 and 488). -/
theorem trace {F : Type} (d : core.ops.deref.Deref F (Sections (σ := σ)))
    (bounds provides : Resolution (σ := σ) → Resolution (σ := σ))
    (bound : Resolution (σ := σ)) :
    core.option.Option.as_deref d none = ok inputs.script ∧
    ∃ p xs it, callee eh = some p ∧ rejected inputs.script keep capture = ok xs ∧
      xs.val = [] ∧ read p xs = ok (none,it) ∧
      (∀ word, Aeneas.Control.Returns p (view none) word ↔ word = exhausted) ∧
      execute p xs bound = ok (some ((binder eh inputs script keep capture bounds provides).install bound)) := by
  refine ⟨by rw [script]; rfl,_,alloc.vec.Vec.new Item,alloc.vec.Vec.new Item,linked eh,?_,rfl,
    (nextNone _ _).mpr ⟨rfl,rfl⟩,normal,?_⟩
  · rw [script,absent]
  · rw [install,emptyBody]

theorem finished (bounds provides : Resolution (σ := σ) → Resolution (σ := σ))
    (bound : Resolution (σ := σ)) (a : bounds bound = bound) (b : provides bound = bound) :
    finishState (binder eh inputs script keep capture bounds provides) bound = some bound :=
  finishResult _ bound a b (install eh inputs script keep capture bounds provides bound)

/-- The same resolution throughout the binder, with no install premise. -/
theorem ordinary [Calls σ]
    (allocate print : Bool) (eh : Bool)
    (boundsCall providesCall : Resolution (σ := σ) → Resolution (σ := σ)) (calls : ProjectedCalls σ)
    (inputs : UndefinedDiagnosticInputs (σ := σ))
    (keep : Sections (σ := σ) → Result Bool) (capture : Sections (σ := σ) → Result Names)
    (bound aliased restored : Resolution (σ := σ))
    (noCommon : bound.has_common = false)
    (tables : ready bound = true)
    (bounds : boundsCall bound = bound)
    (provides : providesCall bound = bound)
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
    fromBinder allocate print (binder eh inputs script keep capture boundsCall providesCall)
      calls inputs bound = some restored ∧
    Writes OrdinaryWrite bound restored ∧ restored.has_common = false ∧
    ready restored = true ∧
    diagnose_live_undefined .alone diagnostics restored inputs =
      ok (.Ok (),restored,fun later => { restored with file_globals := later.file_globals }) := by
  exact ordinary_resolution_preserved allocate print
    (binder eh inputs script keep capture boundsCall providesCall) calls inputs bound aliased restored
    noCommon tables bounds provides (install eh inputs script keep capture boundsCall providesCall bound)
    aliasCall aliases common referenceCall references dynamic lto required diagnostics gnu fixed exe script gc empty

#print axioms absent
#print axioms sourceNone
#print axioms returned
#print axioms install
#print axioms trace
#print axioms finished
#print axioms ordinary
end bald_undefined_diagnose.DriverBinderInstall
