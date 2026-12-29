import DriverGatePair
import DriverScopeJoinRoute

/-! The stripped ld.bfd a.o b.o caller, including repetitions. The
caller may still capture the disk in run and expanded. -/
namespace LinkReference.Equivalence.DriverGatePair
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native Entry paths)
open DriverProductionRoot (between Front calls Inputs Raw expand)
open DriverScopeJoin (Caller Execution)
open DriverFreshExits (argv)

variable {T : Types} {ε G P R D L O : Type}
  {r : Native T ε G P R D L} {j : Work (between T).types ε P R D O}
  {u : Caller (T := T) (joined r j)} {f : Front T} {t : Calls T} {fs : CoreLink.Files}
  {g : G} {pop : P} {batch : Inputs T.Object}
  {p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop)}

/-- Build Execution directly from the fork returns and the table views
of the actual native results. There is no successful bind premise. -/
def execution
    (entry : Entry {joined r j with run := u.run, expanded := u.expanded fs} fs argv g pop)
    (cmd : f.command fs argv = some (r.settings g,paths))
    (opened : expand f fs (r.settings g) paths = some batch)
    (files : r.objects pop = batch.map Raw.object)
    (h : DriverFinishGate.Ready r (leaves r j) pop p)
    (kept : ∀ a, r.bind pop = .ok a → r.kept a = t.kept p.dropped)
    (binding : t.bind (r.settings g) (r.objects pop) p.dropped p.winners =
      (r.bind pop).toOption.map r.binding)
    (diagnose : ∀ a, r.bind pop = .ok a →
      t.undefined (r.settings g) (r.objects pop) (r.binding a) (t.kept p.dropped) =
        (r.diagnose pop a).toOption.map (fun _ => ())) :
    Execution u f t fs :=
  ⟨g,pop,entry,cmd,batch,opened,files,p,gates h kept binding diagnose⟩

/-- Track the error carrier through both Try boundaries. The inner
trace distinguishes the two failures even for identical payloads. -/
theorem exits (entry : Entry {joined r j with run := u.run, expanded := u.expanded fs}
      fs argv g pop) (h : DriverFinishGate.Ready r (leaves r j) pop p) (e : ε) :
    let trace := DriverFinishGate.execute (inner r j) (leaves r j) pop
    (r.bind pop = .error e →
      trace = ([.callMut,.runResidual,.finishResidual],.error e) ∧ u.run fs argv = .error e) ∧
    (∀ a, r.bind pop = .ok a → r.diagnose pop a = .error e →
      trace = ([.callMut,.noMarking,.finishResidual],.error e) ∧ u.run fs argv = .error e) := by
  have start : u.run fs argv =
      (DriverFinishGate.execute (inner r j) (leaves r j) pop).2 := entry.result
  dsimp only
  rw [start,DriverFinishGate.reached (ready h)]
  constructor
  · intro bad
    have stop : (inner r j).bind pop = .error e := bad
    rw [stop]
    exact ⟨rfl,rfl⟩
  · intro a ok bad
    have next : (inner r j).bind pop = .ok a := ok
    rw [next]
    simp only [DriverFinishGate.outer,DriverFinishGate.run,DriverFinishGate.branch,leaves,bad]
    exact ⟨rfl,rfl⟩

#print axioms execution
#print axioms exits
end LinkReference.Equivalence.DriverGatePair
