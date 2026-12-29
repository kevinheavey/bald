import DriverScopeJoinRoute

/-! Recover the sequential image without a global Faithful assumption.
The empty dynamic and unwind jobs justify moving notes past them. -/
namespace LinkReference.Equivalence.DriverScopeJoin
open LinkRoutes
open DriverProductionObserve
open DriverProductionRoot (Front calls)
open DriverFreshExits (argv)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε G P R D L : Type}

private theorem written {c : Calls T} {x us} {p : DriverProductionObserve.Prepared c x us}
    {n : Sites T ε G P R D L} {a : R} {d : D} (o : Output n p a d)
    {disk args} (start : LinkRoutes.Stage.inputs c disk args =
      some ⟨x,us,n.binding a,c.kept p.dropped⟩)
    (ok : c.undefined x us (n.binding a) (c.kept p.dropped) = some ()) :
    LinkRoutes.Stage.link c disk args = some o.jobs.image := by
  have round := o.plan.round (d := p.dropped) (by rw [o.objects]; exact p.comdat)
    (by rw [o.objects]; exact p.classify)
  have last := o.plan.last (d := p.dropped) (by rw [o.objects]; exact p.comdat)
    (by rw [o.objects]; exact p.classify)
  have prog : (⟨x,n.postObjects d,n.postBinding d,c.kept p.dropped⟩ : LinkRoutes.Program T) =
      ⟨x,us,n.binding a,c.kept p.dropped⟩ := by rw [o.objects,o.binding]
  rw [prog] at round last
  obtain ⟨slots,frames,assigned⟩ := round
  simp only [LinkRoutes.Stage.link,start,Option.bind_eq_bind,Option.bind,
    LinkRoutes.Stage.scan,LinkRoutes.Stage.unwind,LinkRoutes.Stage.arrange,
    LinkRoutes.Stage.assign,ok,last,slots,frames,assigned,Option.pure_def,Option.map_some,
    LinkRoutes.Stage.extent,LinkRoutes.Stage.apply,LinkRoutes.Stage.rewrite,
    LinkRoutes.Stage.headers,o.jobs.extent,o.jobs.contents,o.jobs.dynamic,o.jobs.unwind,
    o.jobs.tables,o.jobs.headers,o.identify,Writers.image,o.staticImage,o.noFrames,write_append]
  rfl

namespace Execution
variable {r : Native T ε G P R D L} {u : Caller r} {f : Front T} {t : Calls T}
  {fs : CoreLink.Files} (e : Execution u f t fs)

/-- This uses the original binding in the writer equations, even if
diagnosis mutated its native representation. -/
theorem image {a d} (bound : r.bind e.pop = .ok a) (checked : r.diagnose e.pop a = .ok d)
    (o : Output r e.prep a d) :
    u.run fs argv = .ok o.jobs.image ∧
    LinkRoutes.Stage.link (calls f t) fs argv = some o.jobs.image := by
  constructor
  · rw [e.run,bound]
    change (r.diagnose e.pop a).bind r.checked = _
    rw [checked]
    exact o.result
  · apply written o
    · rw [e.inputs,bound]; rfl
    · rw [e.gates.diagnose a bound,checked]; rfl

/-- A witness is needed only when the native gates both pass. -/
theorem observed (out : ReachedOutput r e.pop e.prep) :
    Observed (calls f t) fs argv {r with run := u.run, expanded := u.expanded fs} e.pop := by
  have start := DriverProductionRoot.prefixRun t serial e.cmd e.opened
  have gs := e.gates
  exact finish e.entry
    ⟨gs.globals,gs.comdat,gs.winners,gs.classify,gs.kept,gs.finish,gs.bind,gs.bound,gs.diagnose⟩
    (fun a ha d hd => by
      obtain ⟨o⟩ := out a ha d hd
      exact ⟨⟨o.binding,o.objects,o.plan,o.native,o.checked,o.assigned,o.jobs,o.staticImage,
        o.noFrames,o.frames,o.addresses,o.buffer,o.capacity,o.touches,o.covers,o.touch,o.mapped,
        o.bounded,o.content,o.tables,o.headers,o.noId,o.identify⟩⟩)
    start rfl (congrArg some e.files.symm) rfl

#print axioms image
#print axioms observed
end Execution
end LinkReference.Equivalence.DriverScopeJoin
