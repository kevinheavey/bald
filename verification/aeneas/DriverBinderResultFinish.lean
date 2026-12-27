import DriverBinderResult
import DriverBinderResultControl
import DriverBinderResultShards

/-! Shard output through the successful resolve_finish constructor, the
three mutable calls and the return of the WithoutGc closure. The ULLBC
backend provides control and operands. Only the COMMON field is
interpreted here inside merge_mid and resolve_finish. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverBinderResult
open DriverBinderQuiet (Predicate Script)
open DriverBinderInstall (Names)
open DriverResolutionState DriverPositiveDiag
open bald_resolve_types (Resolution)
open bald_resolve_walk (Table Report Inputs)
open bald_resolve_walk.DriverBinderResult (Numbered)
open bald_resolve_shard_state (ShardLists)
open Aeneas.Control Control_bald_resolve_run

variable {σ ω τ T R : Type} [Foreign σ] [bald_resolve_walk.Foreign ω]
  [bald_resolve_shard_state.Foreign τ]

/-- The unprojected operands of the successful Resolution constructor
can depend on the entire mid, symbol slice and gathered lists. Their
placeholder has_common is never read. See mergeMoves and finishMoves
for the _27 → _26 → _47 and _126 → _123 → _425 copies. -/
def finish (fields : Mid τ → Slice Symbol → ShardLists → Result (Resolution (σ := σ)))
    (mid : Mid τ) (symbols : Slice Symbol) :
    Result (core.result.Result (Resolution (σ := σ)) anyhow.Error) := do
  let lists ← ShardLists.gather (alloc.vec.Vec.deref mid)
  let rest ← fields mid symbols lists
  ok (.Ok { rest with has_common := lists.has_common })

variable {inst : Table (σ := ω) T} {hears : Report (σ := ω) R}
  {source : Inputs (σ := ω)} {mid : Mid τ}
  {fields : Mid τ → Slice Symbol → ShardLists → Result (Resolution (σ := σ))}
  {symbols : Symbols} {bound : Resolution (σ := σ)}
  (free : Numbered inst source) (walked : Walked inst hears source mid)
  (ran : finish fields mid (alloc.vec.Vec.deref symbols) = ok (.Ok bound))

include free walked ran in
theorem noCommon : bound.has_common = false := by
  unfold finish at ran
  obtain ⟨lists,joined,ran⟩ := PartialLoop.bound ran
  obtain ⟨rest,_,ran⟩ := PartialLoop.bound ran
  change ok (@core.result.Result.Ok _ anyhow.Error
    { rest with has_common := lists.has_common }) = ok (.Ok bound) at ran
  simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at ran
  subst bound
  exact quiet free walked joined

variable (eh : Bool) (inputs : UndefinedDiagnosticInputs (σ := σ)) (pred : Predicate σ)
  (keep : Script σ → Result Bool) (capture : Script σ → Result Names)
  (gnu : inputs.ld_lld = false) (script : inputs.script = none)

include free walked ran gnu script

/-- Every normal execution reaching the Ok assignment visits the flag
copies in this order. The projected writeback is also the payload of
the outer Continue. There are no BinderCalls parameters. -/
theorem fromShards :
    (∀ w, Returns fn_finish finishView w → 199 ∈ w → w = [57,58,160,167,199]) ∧
    bound.has_common = false ∧
    closure eh inputs pred keep capture symbols mid (finish fields) = some (.Ok bound) ∧
    (closure eh inputs pred keep capture symbols mid (finish fields)).bind continueOk = some bound := by
  have clear := noCommon free walked ran
  exact ⟨success,clear,returned eh inputs pred keep capture symbols mid (finish fields) bound
    ran gnu script clear⟩

/-- At the existing diagnosis boundary only the downstream obligations
remain. The compatibility equation works for every choice of out-of-domain
continuations, even ones that overwrite the resolution. -/
theorem ordinary [Calls σ] (allocate print : Bool) (later : ProjectedCalls σ)
    (aliased restored : Resolution (σ := σ))
    (tables : ready bound = true)
    (aliasCall : later.discarded_alias_values inputs bound = some aliased)
    (aliases : Writes AliasWrite bound aliased)
    (common : allocate = true → later.discard_common inputs aliased = some aliased)
    (referenceCall : later.check_script_discarded_references inputs false (some none) aliased = some restored)
    (references : Writes RestoreWrite aliased restored)
    (dynamic : later.bind inputs restored = some restored)
    (lto : later.check inputs none restored = some ())
    (required : EmptyRequired σ) (diagnostics)
    (fixed : inputs.pic = false) (exe : inputs.shared = false)
    (gc : inputs.gc_sections = false) (empty : inputs.require_defined.val = []) :
    ((closure eh inputs pred keep capture symbols mid (finish fields)).bind continueOk).bind
      (fun initial => (route allocate print).bind fun sites => atDiagnosis later inputs sites initial) =
        some restored ∧
    (∀ a b, fromBinder allocate print (calls eh inputs pred keep capture script a b)
      later inputs bound = some restored) ∧
    Writes OrdinaryWrite bound restored ∧ restored.has_common = false ∧ ready restored = true ∧
    diagnose_live_undefined .alone diagnostics restored inputs =
      ok (.Ok (),restored,fun later => { restored with file_globals := later.file_globals }) := by
  obtain ⟨_,clear,_,outer⟩ := fromShards free walked ran eh inputs pred keep capture gnu script
  obtain ⟨arrived,writes,flag⟩ := afterFinish allocate print later inputs bound aliased restored
    clear aliasCall aliases common referenceCall references dynamic lto gnu exe script gc
  have ready' := transport writes tables
  refine ⟨?_,?_,writes,flag,ready',serial required diagnostics restored inputs gnu fixed exe empty ready'⟩
  · rw [outer,Option.bind_some]
    exact arrived
  · intro a b
    unfold fromBinder
    rw [agrees eh inputs pred keep capture symbols mid (finish fields) bound ran gnu clear script a b,
      outer,Option.bind_some]
    exact arrived

#print axioms noCommon
#print axioms fromShards
#print axioms ordinary
end bald_undefined_diagnose.DriverBinderResult
