import DriverDiagnosedBinderWalk
import DriverDiagnosedBinderTry

/-! Resolve the binder portion of Earlier. The reader supplies the
uninterpreted constructor operands, not a second Resolution to compare
with the one returned by the closure. -/
namespace LinkReference.Equivalence.DriverDiagnosedBinder
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverResolutionState DriverDiagnoseJoin
open DriverBinderResult (Mid Symbols finish closure continueOk)
open DriverBinderQuiet (Script Predicate)
open bald_resolve_shard_state (ShardLists)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

abbrev Res (δ : Type) [Foreign δ] := bald_undefined_diagnose.bald_resolve_types.Resolution (σ := δ)

/-- The successful constructor's remaining fields and the actual
arguments of the projected closure. No BinderCalls parameter. -/
structure Entry (δ β : Type) [Foreign δ] [bald_resolve_shard_state.Foreign β] where
  mid : Mid β
  symbols : Symbols
  fields : Mid β → Slice DriverBinderResult.Symbol → ShardLists → Result (Res δ)
  eh : Bool
  pred : Predicate δ
  keep : Script δ → Result Bool
  capture : Script δ → Result DriverBinderInstall.Names
  args : UndefinedDiagnosticInputs (σ := δ)
  diagnostics : bald_args_diagnostics.Diagnostics (σ := δ)

variable {δ β : Type} [Foreign δ] [bald_resolve_shard_state.Foreign β]
  (e : Entry δ β) (q : Path δ) (rest : Res δ) (lists : ShardLists)

def Entry.resolve := finish e.fields e.mid e.symbols.deref

def Entry.bound : Job δ :=
  ⟨e.diagnostics,{ rest with has_common := lists.has_common },e.args⟩

def Entry.read : Option (Job δ) :=
  match e.resolve.match with
  | .ok (.Ok r) => some ⟨e.diagnostics,r,e.args⟩
  | _ => none

theorem assembled (gather : ShardLists.gather e.mid.deref = ok lists)
    (fields : e.fields e.mid e.symbols.deref lists = ok rest) :
    e.resolve = ok (.Ok (e.bound rest lists).res) ∧ e.read = some (e.bound rest lists) := by
  have ran : e.resolve = ok (.Ok (e.bound rest lists).res) := by
    simp only [Entry.resolve,finish,gather,fields,bind_ok]
    rfl
  exact ⟨ran,by rw [Entry.read,ran]; rfl⟩

variable (j : Job δ) (aliased restored : Res δ)

/-- Normal-return obligations strictly downstream of the closure. -/
structure Later : Prop where
  empty : q.elf.dynamic.require_defined.val = []
  gnu : j.args.ld_lld = false
  script : j.args.script = none
  aliasCall : q.sites.discarded_alias_values (arguments j) j.res = some aliased
  aliases : Writes AliasWrite j.res aliased
  common : q.allocate = true → q.sites.discard_common (arguments j) aliased = some aliased
  referenceCall : q.sites.check_script_discarded_references (arguments j) false
    (some none) aliased = some restored
  references : Writes RestoreWrite aliased restored
  dynamic : q.sites.bind (arguments j) restored = some restored
  lto : q.sites.check (arguments j) none restored = some ()

/-- The incoming Path's finish member is overwritten unconditionally. -/
def pathFor (script : j.args.script = none) (a b : Res δ → Res δ) : Path δ :=
  { q with finish := DriverBinderResult.calls e.eh (arguments j) e.pred e.keep e.capture script a b }

theorem earlier (h : Later q j aliased restored) (clear : j.res.has_common = false)
    (a b : Res δ → Res δ) :
    Earlier (pathFor e q j h.script a b) j aliased restored := by
  let fallback := DriverBinderInstall.binder e.eh (arguments j) h.script e.keep e.capture a b
  exact ⟨h.empty,h.gnu,h.script,clear,
    DriverBinderQuiet.default_bounds (arguments j) e.pred fallback j.res h.script,
    DriverBinderQuiet.apply_common_provides (arguments j) e.pred fallback j.res h.gnu clear,
    DriverBinderInstall.install e.eh (arguments j) h.script e.keep e.capture a b j.res,
    h.aliasCall,h.aliases,h.common,h.referenceCall,h.references,h.dynamic,h.lto⟩

def Entry.returned :=
  closure e.eh (arguments j) e.pred e.keep e.capture e.symbols e.mid (finish e.fields)

def post (initial : Res δ) :=
  (DriverResolutionState.route q.allocate q.print).bind fun sites =>
    atDiagnosis q.sites (arguments j) sites initial

/-- At the two Try sites preserve Rust errors. On Continue plug the
actual resolve payload into the closure and pass its result to run.
The value projected here stops just before diagnosis. -/
def resume (value : Result (core.result.Result (Res δ) anyhow.Error)) :=
  both value
    (fun x => closure e.eh (arguments j) e.pred e.keep e.capture e.symbols e.mid
      (fun _ _ => ok (.Ok x)))
    (fun y => ok ((post q j y).map core.result.Result.Ok))

theorem rejected (err : anyhow.Error) :
    resume e q j (ok (.Err err)) = ok (some (.Err err)) :=
  (propagate err _ _).1

/-- Keep the actual partial closure, the two Try branches and the
diagnostic writeback in one observation. -/
structure Return : Prop where
  resolved : e.resolve = ok (.Ok j.res)
  returned : e.returned j = some (.Ok j.res)
  continued : (e.returned j).bind continueOk = some j.res
  arrives : ((e.returned j).bind continueOk).bind (post q j) = some restored
  resumed : resume e q j e.resolve = ok (some (.Ok restored))
  cold : ∀ (script : j.args.script = none) a b,
    fromBinder q.allocate q.print (pathFor e q j script a b).finish q.sites (arguments j) j.res =
      some restored
  writes : Writes OrdinaryWrite j.res restored
  live : @diagnose_live_undefined δ _ q.installed .alone j.diagnostics restored (arguments j) =
    ok (.Ok (),restored,fun later => { restored with file_globals := later.file_globals })

variable {ρ : Type} [bald_resolve_walk.Foreign ρ]
  {source : bald_resolve_walk.Inputs (σ := ρ)} {ops : Methods ρ}

theorem returned (free : bald_resolve_walk.DriverBinderResult.Numbered ops.table source)
    (runs : DriverBinderResult.Walked ops.table ops.report source e.mid)
    (ran : e.resolve = ok (.Ok j.res)) (h : Later q j aliased restored)
    (fixed : j.args.pic = false) (exe : j.args.shared = false) (gc : j.args.gc_sections = false)
    {a b} (out : Outcome (pathFor e q j h.script a b) j restored) :
    Return e q j restored := by
  let _ : Calls δ := q.installed
  obtain ⟨_,_,back,cont⟩ := DriverBinderResult.fromShards free runs
    (fields := e.fields) (symbols := e.symbols) ran e.eh (arguments j) e.pred e.keep e.capture
    h.gnu h.script
  obtain ⟨arrived,cold,edits,_,_,live⟩ := DriverBinderResult.ordinary free runs
    (fields := e.fields) (symbols := e.symbols) ran e.eh (arguments j) e.pred e.keep e.capture
    h.gnu h.script q.allocate q.print q.sites aliased restored out.binder h.aliasCall h.aliases
    h.common h.referenceCall h.references h.dynamic h.lto
    (DriverQuietRequired.installed q.base q.policy) j.diagnostics fixed exe gc rfl
  refine ⟨ran,back,cont,arrived,?_,fun _ => cold,edits,live⟩
  have hit : post q j j.res = some restored := by
    rw [cont,Option.bind_some] at arrived
    exact arrived
  have body : closure e.eh (arguments j) e.pred e.keep e.capture e.symbols e.mid
      (fun _ _ => ok (.Ok j.res : core.result.Result _ anyhow.Error)) = some (.Ok j.res) := by
    unfold Entry.resolve at ran
    unfold closure at back ⊢
    rw [ran] at back
    exact back
  unfold resume
  rw [ran,proceed _ _ _ _ body,hit]
  rfl

/-- Except distinguishes a binder error from reaching the diagnostic
call. In the second case keep the full Rust result, including a possible
diagnostic error, for the caller's GNU error handling. -/
def invoke (value : Result (core.result.Result (Res δ) anyhow.Error)) := do
  let _ ← DriverBinderInstall.rejected j.args.script e.keep e.capture
  let reached ← resume e q j value
  match reached with
  | none => ok none
  | some (.Err err) => ok (some (Except.error err))
  | some (.Ok r) =>
    let ns ← names q
    let answer ← @diagnose_live_undefined δ _ q.installed .alone j.diagnostics r
      { j.args with require_defined := ns }
    ok (some (.ok answer))

theorem errors (absent : j.args.script = none) (err : anyhow.Error) (failure : Error) :
    invoke e q j (ok (.Err err)) = ok (some (.error err)) ∧
    invoke e q j (fail failure) = fail failure := by
  constructor
  · simp only [invoke,absent,DriverBinderInstall.absent,bind_tc_ok,rejected]
  · simp [invoke,absent,DriverBinderInstall.absent,resume,both]

theorem Return.invoke (h : Return e q j restored) (absent : j.args.script = none)
    (empty : q.elf.dynamic.require_defined.val = []) :
    DriverDiagnosedBinder.invoke e q j e.resolve =
      ok (some (.ok (.Ok (),restored,fun later => { restored with file_globals := later.file_globals }))) := by
  have early : names q = ok (Slice.new String) :=
    (@DriverQuietRequired.early _ _ q.policy q.elf q.dsos empty).2
  have live := h.live
  simp only [arguments,absent] at live
  simp only [DriverDiagnosedBinder.invoke,absent,DriverBinderInstall.absent,bind_tc_ok,h.resumed,
    early,live]

#print axioms errors
#print axioms Return.invoke
#print axioms assembled
#print axioms earlier
#print axioms rejected
#print axioms returned
end LinkReference.Equivalence.DriverDiagnosedBinder
