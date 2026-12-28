import DriverCommonBridgeBound
import DriverCommonBridgeUse

/-! Install the projected calls in the diagnosis path. Keep the real
alias and restored-reference write footprints. The field at _425 is
supplied by gather even when the input template has a stale true bit. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverCommonBridge
open bald_undefined_diagnose
open DriverBinderResult DriverResolutionState DriverProductionRefusal
open DriverDiagClosed DriverDiagnoseJoin DriverResolvedStrong BindFinish
open DriverBinderQuiet (Predicate Script)
open DriverBinderInstall (Names)
open DriverProductionEligibility (ShardTable)
open bald_resolve_walk (Inputs Table Report)
open bald_resolve_shard_state (ShardLists)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ρ β δ α T R : Type} [bald_resolve_walk.Foreign ρ]
  [bald_resolve_shard_state.Foreign β] [bald_undefined_diagnose.Foreign δ] [SharedTypes.Foreign α]
  {tab : Table (σ := ρ) T} {log : Report (σ := ρ) R} {src : Inputs (σ := ρ)}
  {j : Job δ} {l : ShardLists} {first : Nat} {tables : List (ShardTable β)}
  {m : BaldStage.Match} {infos : Nat → Relr.Elf.Objects.FileInfo}
  {a : BaldStage.Program α} {on : Nat → bald_resolve_walk.Contents}
  (rows : bald_resolve_walk.Together src (on 0) a.files m pair [] infos infos)
  (ws : Fin 16 → Region tab log src β)
  (ids : Gathered j first tables (alloc.vec.Vec.deref (collect ws)) l)
  (symbols : Symbols)
  (q : Path δ) (eh : Bool) (pred : Predicate δ)
  (keep : Script δ → Result Bool) (capture : Script δ → Result Names)
  (script : j.args.script = none)

/-- The two total continuations in the path are cold. The absent
script install is the extracted body, including its empty input. -/
def install (q : Path δ) (j : Job δ) (eh : Bool) (pred : Predicate δ)
    (keep : Script δ → Result Bool) (capture : Script δ → Result Names)
    (script : j.args.script = none) : Path δ :=
  let installed := DriverBinderResult.calls eh (arguments j) pred keep capture script
    q.finish.default_bounds q.finish.apply_common_provides
  {q with finish := installed}

variable {aliased restored : BoundResolution δ}
  (empty : q.elf.dynamic.require_defined.val = []) (gnu : j.args.ld_lld = false)
  (aliasCall : q.sites.discarded_alias_values (arguments j) (assembled j l).res = some aliased)
  (aliases : Writes AliasWrite (assembled j l).res aliased)
  (discard : q.allocate = true → q.sites.discard_common (arguments j) aliased = some aliased)
  (refs : q.sites.check_script_discarded_references (arguments j) false
    (some none) aliased = some restored)
  (edits : Writes RestoreWrite aliased restored)
  (dynamic : q.sites.bind (arguments j) restored = some restored)
  (lto : q.sites.check (arguments j) none restored = some ())

include rows ids symbols empty gnu aliasCall aliases discard refs edits dynamic lto in
theorem earlier :
    Earlier (install q j eh pred keep capture script) (assembled j l) aliased restored := by
  have clear := boundClear rows ws ids symbols
  let rest := DriverBinderInstall.binder eh (arguments j) script keep capture
    q.finish.default_bounds q.finish.apply_common_provides
  exact ⟨empty,gnu,script,clear,
    DriverBinderQuiet.default_bounds (arguments j) pred rest _ script,
    DriverBinderQuiet.apply_common_provides (arguments j) pred rest _ gnu clear,
    DriverBinderInstall.install eh (arguments j) script keep capture
      q.finish.default_bounds q.finish.apply_common_provides _,
    aliasCall,aliases,discard,refs,edits,dynamic,lto⟩

variable {σ : Type} [bald_resolve_assign.Foreign σ]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {base : Nat → Nat} {final : List (Assign.Global (σ := σ))}

include rows ids empty gnu aliasCall aliases discard refs edits dynamic lto in
/-- The operational binder and the installed path start at the same
constructor. Derive readiness from pre-projection tags and the numeric
bound on the gathered indices, with no finish, ready or flag premise. -/
theorem diagnose (strip : Bool)
    (order : m.slots = [0,1]) (same : Projection a j) (gc : a.settings.gc = false)
    (carried : Carried spell final src on base a.files a.binding)
    (few : first < 2^32) (grown : first ≤ final.length) (defined : ∀ g ∈ final, Defined g) :
    let bound := assembled j l
    let path := install q j eh pred keep capture script
    DriverGnuDomain.Domain DriverPositiveExample.PC.files
      (DriverGnuDomain.argv strip DriverStripParity.Controls.paths) ∧
    AsksSystemFor DriverGnuDomain.inv DriverPositiveExample.PC.files
      (DriverGnuDomain.argv strip DriverStripParity.Controls.paths) DriverPositiveExample.PC.program ∧
    src.files.val.map (fun f => f.symbols.val.length) = [3,2] ∧
    (∀ sh ∈ (collect ws).val, sh.saw_common = false) ∧
    (closure eh (arguments j) pred keep capture symbols (collect ws)
      (finish (fun _ _ _ => ok j.res))).bind continueOk = some bound.res ∧
    (∀ (fields : Mid β → Slice DriverBinderResult.Symbol → ShardLists → Result (BoundResolution δ)) stale,
      fields (collect ws) (alloc.vec.Vec.deref symbols) l = ok {j.res with has_common := stale} →
      (closure eh (arguments j) pred keep capture symbols (collect ws)
        (finish fields)).bind continueOk = some bound.res) ∧
    bound.res.has_common = false ∧ l.has_common = false ∧
    aliased.has_common = false ∧ Outcome path bound restored ∧
    restored.file_globals.val.map (fun row => row.val) = a.binding.files ∧
    restored.has_common = DriverPcCombine.pcCommon ∧
    ∀ later : BoundResolution δ,
      ({restored with file_globals := later.file_globals}).has_common = false ∧
      Uses (actual bound restored) {restored with file_globals := later.file_globals} := by
  have e := earlier (on := on) (a := a) rows ws ids symbols q eh pred keep capture script empty gnu
    aliasCall aliases discard refs edits dynamic lto
  have asm := DriverDiagClosed.transport carried same ids defined
  have ranks : ∀ g ∈ j.res.globals.val, g.rank = 3#u8 := by
    intro g mem
    obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
    obtain ⟨_,slot,rank,_⟩ := asm.copy i g hit
    exact rank.trans (defined _ (List.mem_of_getElem? slot)).1
  have valid := DriverProductionEligibility.valid ids.placed (by rw [ids.size]; exact few)
    ids.gather (final := final) (res := j.res) (by rw [ids.size]; exact asm)
    (by rw [ids.size]; exact grown)
  have outcome := DriverDiagnoseJoin.through _ _ _ _ e same.fixed same.exe
    (same.gc.trans gc) ranks valid
  have clear := e.noCommon
  have aliasFlag : aliased.has_common = false := by rw [aliases.rest]; exact clear
  have outer := (fromShards (numbered rows tab) (provenance ws) (constructed ws ids symbols)
    eh (arguments j) pred keep capture gnu script).2.2.2
  have proj : Projection a (assembled j l) :=
    ⟨same.gc,same.fixed,same.exe,same.files,same.slot,same.numbers,same.size,same.globals,same.kept⟩
  exact ⟨(intake strip).1,(intake strip).2.1,population rows order,flags rows ws,outer,
    fun fields stale run => (fromShards (numbered rows tab) (provenance ws)
      (atCall ws ids symbols fields stale run) eh (arguments j) pred keep capture gnu script).2.2.2,
    clear,clear,aliasFlag,outcome,(Outcome.slots _ _ _ outcome proj).1,outcome.common.trans numeric.2.2.symm,
    fun later => ⟨outcome.common,uses outcome gnu (same.gc.trans gc) later⟩⟩

#print axioms earlier
#print axioms diagnose
end LinkReference.Equivalence.DriverCommonBridge
