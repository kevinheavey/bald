import DriverCommonGates

/-! One stripped ld.bfd execution. All three exits use the same prepared
population and the same discarded value, including when diagnosis changes
the resolution passed on to the writer. -/
namespace LinkReference.Equivalence.DriverCommonGates
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native Entry paths)
open DriverProductionRoot (between Front calls Inputs Raw expand)
open DriverScopeJoin (Caller Execution)
open DriverKeptGate (Carrier Site View masks observe)
open DriverGatePair (Work leaves joined)
open DriverFreshExits (argv)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε A M V G P R D L O : Type}
  {r : Native T ε G P R D L} {j : Work (between T).types ε P R D O}
  {f : Front T} {t : Calls T} {g : G} {pop : P}
  {k : Carrier A M R} {slice : T.Dropped → M} {plan : Plan T ε A}
  {q : DriverComdatPrep.Projection T ε} {v : View M V}
  {u : Caller (T := T) (joined (observe v k r) j)} {fs : CoreLink.Files}
  {batch : Inputs T.Object}

abbrev pilotTable (q : DriverComdatPrep.Projection T ε) (t : Calls T)
    (plan : Plan T ε A) (k : Carrier A M R) (slice : T.Dropped → M)
    (project : R → T.Binding) :=
  table (DriverComdatPrep.table q t) plan k slice project

variable {p : DriverProductionObserve.Prepared (calls f (pilotTable q t plan k slice r.binding))
    (r.settings g) (r.objects pop)}

/-- It suffices to check the diagnostic reader on the installed result
and the original discarded slice. There is no Ok requirement on either
call and no diagnostic obligation for a failed resolver. -/
def execution
    (entry : Entry {joined (observe v k r) j with run := u.run, expanded := u.expanded fs}
      fs argv g pop)
    (cmd : f.command fs argv = some (r.settings g,paths))
    (opened : expand f fs (r.settings g) paths = some batch)
    (files : r.objects pop = batch.map Raw.object)
    (h : DriverFinishGate.Ready r (leaves r j) pop p)
    (site : Site k r pop slice (t.collects (r.settings g)))
    (capture : site.finish p.dropped =
      (plan (r.settings g) (r.objects pop) p.dropped (r.winners pop)).finish)
    (view : q.masks = masks v ∘ slice)
    (diagnose : ∀ a, (reached p).raw = .ok a →
      let z := (reached p).job k (slice p.dropped) a
      t.undefined (r.settings g) (r.objects pop) (r.binding z) ((observe v k r).kept z) =
        (r.diagnose pop z).toOption.map (fun _ => ())) :
    Execution u f (pilotTable q t plan k slice r.binding) fs := by
  have ready : DriverFinishGate.Ready (observe v k r) (leaves (observe v k r) j) pop p :=
    ⟨h.before,h.comdat,h.globals,h.options,h.winners,h.classify,h.preCore⟩
  have kept := DriverKeptGate.kept (v := v) p site h.comdat q.masks
    (congrFun view.symm p.dropped) rfl
  refine DriverGatePair.execution entry cmd opened files ready kept (binding h site capture) ?_
  intro z ok
  erw [← kept z ok]
  change r.bind pop = .ok z at ok
  rw [result h site capture] at ok
  cases raw : (reached p).raw with
  | error => rw [raw] at ok; cases ok
  | ok a =>
    rw [raw] at ok
    cases Except.ok.inj ok
    exact diagnose a raw

/-- Raw failure propagates through both residuals. A diagnostic failure
occurs after noMarking. Completion can still fail after unpack. -/
theorem trace
    (entry : Entry {joined (observe v k r) j with run := u.run, expanded := u.expanded fs}
      fs argv g pop)
    (h : DriverFinishGate.Ready r (leaves r j) pop p)
    (site : Site k r pop slice (t.collects (r.settings g)))
    (capture : site.finish p.dropped =
      (plan (r.settings g) (r.objects pop) p.dropped (r.winners pop)).finish) :
    let n := observe v k r
    let path := DriverFinishGate.execute (DriverGatePair.inner n j) (leaves n j) pop
    path.2 = u.run fs argv ∧ path =
      match (reached p).raw with
      | .error e => ([.callMut,.runResidual,.finishResidual],.error e)
      | .ok a =>
        match r.diagnose pop ((reached p).job k (slice p.dropped) a) with
        | .error e => ([.callMut,.noMarking,.finishResidual],.error e)
        | .ok d => ([.callMut,.noMarking,.unpack],j.complete (j.pack d)) := by
  have ready : DriverFinishGate.Ready (observe v k r) (leaves (observe v k r) j) pop p :=
    ⟨h.before,h.comdat,h.globals,h.options,h.winners,h.classify,h.preCore⟩
  refine ⟨entry.result.symm,?_⟩
  rw [DriverFinishGate.reached (DriverGatePair.ready ready)]
  simp only [DriverGatePair.inner,DriverBoundGate.install,DriverGatePair.checkedSites,
    observe,result h site capture,leaves]
  cases (reached p).raw with
  | error => rfl
  | ok a =>
    simp only [Except.map,DriverFinishGate.outer,DriverFinishGate.run,DriverFinishGate.branch]
    cases r.diagnose pop ((reached p).job k (slice p.dropped) a) <;> rfl

#print axioms execution
#print axioms trace
end LinkReference.Equivalence.DriverCommonGates
