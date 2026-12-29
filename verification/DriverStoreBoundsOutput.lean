import DriverStoreBounds

/-! Supply the bound to the actual constructor consumed by
DriverScopeJoin.Execution.image. The remaining arguments start at
Output.content. No change to mapping, assignment or dispatch. -/
namespace DriverStoreBounds
open LinkRoutes LinkReference.Equivalence.DriverProductionObserve

def output {T : Types} {ε G P R D L : Type} {c : Calls T}
    {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R D L}
    {p : Prepared c x us} {a : R} {d : D}
    (binding : r.postBinding d = r.binding a) (objects : r.postObjects d = us)
    (plan : Layout c x (r.postObjects d) (r.postBinding d) p.classes (c.kept p.dropped))
    (native : L) (checked : r.checked d = (r.layout d).bind r.emit)
    (assigned : r.layout d = .ok native)
    (jobs : Writers c x us (r.binding a) plan.frames plan.addresses)
    (staticImage : jobs.two = []) (noFrames : jobs.three = [])
    (frames : r.frames native = plan.frames) (addresses : r.addresses native = plan.addresses)
    (buffer : r.buffer native = (do
      let z ← r.fresh native
      let i ← r.content native z
      let t ← r.tables native i
      r.headers native t))
    (capacity : Nat) (touches : List Nat)
    (covers : jobs.size ≤ capacity) (touch : ∀ i ∈ touches, i < capacity)
    (mapped : (r.fresh native).toOption = DriverFreshZeros.mapped capacity jobs.size touches)
    (e : Evidence jobs) :=
  Output.mk (p := p) binding objects plan native checked assigned jobs staticImage noFrames
    frames addresses buffer capacity touches covers touch mapped (bounded e staticImage noFrames)

#print axioms output
end DriverStoreBounds
