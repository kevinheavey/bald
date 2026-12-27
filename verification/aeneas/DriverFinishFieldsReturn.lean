import DriverFinishFieldsOperands
import DriverFinishFieldsCalls

/-! Execute the projected constructor only on the success arm of
resolve_finish. Its two Rust error returns bypass the constructor.
The surrounding Entry reader already excludes those arms. -/
namespace LinkReference.Equivalence.DriverFinishFields
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverDiagnosedBinder DriverBinderResult DriverProductionRefusal
open bald_resolve_shard_state (ShardLists)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {σ δ β O : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_assign.Calls σ]
  [Foreign δ] [bald_resolve_shard_state.Foreign β]
  (a : Inputs σ δ β O) (inst : bald_resolve_assign.order.Others (σ := σ) O)
  (e : Entry δ β) (lists : ShardLists) (r : Settled σ O)

def settle (mid : Mid β) (symbols : Slice DriverBinderResult.Symbol) (l : ShardLists) :=
  bald_resolve_assign.order.settle inst a.arena (collected a mid) a.globals (alloc.vec.Vec.new _)
    a.keys a.plan (a.start mid symbols l)

def fields (mid : Mid β) (symbols : Slice DriverBinderResult.Symbol) (l : ShardLists) :
    Result (Res δ) := do
  let final ← settle a inst mid symbols l
  match (decode Control_bald_resolve_run.data_fn_finish).bind (execute a final l) with
  | some v => ok v
  | none => fail .undef

/-- The caller supplies the closure arguments. Its old fields function
is overwritten even on inputs where it would fail. -/
def install : Entry δ β := { e with fields := fields a inst }

def job : Job δ := ⟨e.diagnostics,result a r lists,e.args⟩

theorem finish_ok (ran : settle a inst e.mid e.symbols.deref lists = ok r) :
    (install a inst e).fields e.mid e.symbols.deref lists = ok (result a r lists) := by
  change fields a inst e.mid e.symbols.deref lists = _
  simp only [fields,ran,bind_ok,normalReturn]

theorem reads (gather : ShardLists.gather e.mid.deref = ok lists)
    (ran : settle a inst e.mid e.symbols.deref lists = ok r) :
    (install a inst e).resolve = ok (.Ok (result a r lists)) ∧
    (install a inst e).read = some (job a e lists r) :=
  assembled (install a inst e) (result a r lists) lists gather (finish_ok a inst e lists r ran)

theorem failed {err} (gather : ShardLists.gather e.mid.deref = ok lists)
    (ran : settle a inst e.mid e.symbols.deref lists = fail err) :
    (install a inst e).resolve = fail err ∧ (install a inst e).read = none := by
  have bad : (install a inst e).resolve = fail err := by
    simp only [Entry.resolve,install,finish,fields,gather,bind_ok,ran,bind_fail]
  exact ⟨bad,by rw [Entry.read,bad]; rfl⟩

omit [bald_resolve_assign.Calls σ] in
theorem unchanged :
    let res := result a r lists
    let s := a.read r.2.2.2.2
    res.globals.val = r.2.2.1.val.map (global a.copy) ∧
    res.globals.val.map (·.def) = r.2.2.1.val.map (fun g => definition g.def) ∧
    res.file_globals = s.files ∧ res.values = r.2.2.2.1 ∧
    res.shards = index a.copy r.2.1 ∧ res.undefined = s.undefined ∧
    res.undefined_tail = alloc.vec.Vec.len r.2.2.1 ∧ res.has_common = lists.has_common ∧
    res.absolute_assigned = res.fixed_assigned := by
  refine ⟨by simp [result,construct,vector],?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp [result,construct,vector,Function.comp_def,global]

/-- No independently returned binding may replace even one field. -/
theorem reject (gather : ShardLists.gather e.mid.deref = ok lists)
    (ran : settle a inst e.mid e.symbols.deref lists = ok r)
    (other : Res δ) (different : other ≠ result a r lists) :
    (install a inst e).resolve ≠ ok (.Ok other) ∧
    (install a inst e).read ≠ some ⟨e.diagnostics,other,e.args⟩ := by
  obtain ⟨resolved,read⟩ := reads a inst e lists r gather ran
  rw [resolved,read]
  constructor
  · intro h
    change ok (@core.result.Result.Ok _ anyhow.Error (result a r lists)) = ok (.Ok other) at h
    simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at h
    exact different h.symm
  · exact fun h => different (congrArg Job.res (Option.some.inj h)).symm

#print axioms finish_ok
#print axioms reads
#print axioms failed
#print axioms unchanged
#print axioms reject
end LinkReference.Equivalence.DriverFinishFields
