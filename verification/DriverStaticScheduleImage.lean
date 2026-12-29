import DriverStaticSchedule
import DriverScopeJoinWriter

namespace LinkReference.Equivalence.DriverStaticSchedule
open LinkRoutes DriverProductionObserve DriverEmptyDynamic
variable {T : Types} {ε G P R U L D F S Par I A : Type} {a : R} {d : U}
  {capture : L → Capture D F S Par I ε A}

open DriverScopeJoin
open DriverProductionRoot (Front calls)
open DriverFreshExits (argv)

/-- Identify the actual interleaved result with both returns, using
separation only for this last byte comparison. -/
theorem image {n : Native T ε G P R U L} {u : Caller n} {f : Front T} {t : Calls T}
    {fs : CoreLink.Files} (exec : Execution u f t fs)
    (bound : n.bind exec.pop = .ok a) (diag : n.diagnose exec.pop a = .ok d)
    (e : Evidence n exec.prep a d capture) (apart : LinkRoutes.Apart (queue e.jobs)) :
    u.run fs argv = .ok e.schedule.result ∧
    LinkRoutes.Stage.link (calls f t) fs argv = some e.schedule.result := by
  rw [e.result apart]
  exact exec.image bound diag e.output

/-- Discharge the writer premise of Execution.observed on this caller.
Determinism pins both native values even when their projections coincide. -/
theorem observed {n : Native T ε G P R U L} {u : Caller n} {f : Front T} {t : Calls T}
    {fs : CoreLink.Files} (exec : Execution u f t fs)
    (bound : n.bind exec.pop = .ok a) (diag : n.diagnose exec.pop a = .ok d)
    (e : Evidence n exec.prep a d capture) :
    Observed (calls f t) fs argv {n with run := u.run, expanded := u.expanded fs} exec.pop := by
  apply exec.observed
  intro x bind y ok
  cases Except.ok.inj (bound.symm.trans bind)
  cases Except.ok.inj (diag.symm.trans ok)
  exact ⟨e.output⟩

#print axioms observed
#print axioms image
end LinkReference.Equivalence.DriverStaticSchedule
