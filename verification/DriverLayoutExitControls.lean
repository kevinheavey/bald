import DriverLayoutExit

/-! Controls distinguish a caller failure from a successful layout,
a swallowed error, a second layout, and a failed emitter. -/
namespace LinkReference.Equivalence.DriverLayoutExit
open DriverProductionObserve (Sites Entry Gates)
open DriverFreshExits (State)

variable {T : LinkRoutes.Types} {ε G P R D L : Type}
  {s : State} {r : Sites T ε G P R D L} {c : Calls ε D L} {d : D} {e : ε}

/-- On a post-resolution error, neither a successful sparse call nor a
successful compute can rescue the invocation. This holds even on a
machine on which a layout failure could be retried. -/
theorem postError (o : Ordinary ε) (path : c.path d = o.path)
    (resolved : o.resolution = .ok ()) (policy : o.policy = .ok ())
    (deps : o.dependencies.getD (.ok ()) = .ok ()) (bad : o.apply = .error e) :
    caller s c d = .error e := by
  rw [caller,Path.reduce,path,Ordinary.failure,resolved,policy,deps,bad]
  rfl

/-- The guard matters. With a true guard even an error payload can
change, and a successful first attempt still bypasses the second. -/
example (x y : ε) (k : L → Checks ε) (tail : L → Except ε ByteArray) :
    dispatch true (.error x) (.error y) k tail = .error y := rfl

example (v : L) (retry : Except ε L) (k : L → Checks ε) (tail : L → Except ε ByteArray) :
    dispatch true (.ok v) retry k tail = (k v).resume (tail v) := rfl

example {l} (bad : (c.checks l).debug = .error e) : emit c l = .error e := by
  rw [emit,Checks.resume,bad]

example {l msg} (good : (c.checks l).debug = .ok ())
    (bad : (c.checks l).required = .error msg) :
    emit c l = .error ((c.checks l).resolutionError msg) := by
  rw [emit,Checks.resume,good,bad]

/-- Preserve the exact error all the way out of Entry and rule out
a successful Output at this same diagnosis. -/
theorem propagated {t : LinkRoutes.Calls T} {x us fs args group pop v}
    {p : DriverProductionObserve.Prepared t x us}
    (a : s.cache ≠ some "a.o") (b : s.cache ≠ some "b.o")
    (entry : Entry (project s c r) fs args group pop)
    (g : Gates (project s c r) pop p)
    (bound : r.bind pop = .ok v) (diag : r.diagnose pop v = .ok d)
    (bad : layout c d = .error e) :
    r.run fs args = .error e ∧ ¬Nonempty (DriverProductionObserve.Output (project s c r) p v d) := by
  let u := project s c r
  have fail : u.checked d = .error e := by
    have eq : u.checked d = (layout c d).bind u.emit := checked s c r a b d
    rw [eq,bad]; rfl
  constructor
  · change u.run fs args = _
    rw [entry.result,g.finish,show u.bind pop = .ok v from bound]
    change u.bound pop v = _
    rw [g.bound v bound,show u.diagnose pop v = .ok d from diag]
    exact fail
  · rintro ⟨o⟩
    cases (fail.symm.trans o.result)

#print axioms postError
#print axioms propagated
end LinkReference.Equivalence.DriverLayoutExit
