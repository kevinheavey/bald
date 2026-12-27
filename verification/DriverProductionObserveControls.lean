import DriverProductionObserve
import DriverFreshExitsCases

/-! Polarity at the two native error gates and at the file boundary.
There is no example driver which fabricates output for a known disk. -/
namespace LinkReference.Equivalence.DriverProductionObserve
open LinkRoutes LinkSchedule
open DriverUnifiedScope (InputKind Scope snapshot)
open DriverFreshExits (argv)
open DriverFreshExits.Cases (cold)
open DriverRouteEvidence.Witness (j1)

/-- Each distinct input reaches the fresh loaded branch of the guard
calculation, even with cache probes willing to accept. -/
theorem eligible (k : InputKind) :
    Scope (snapshot k) argv ∧
    HandsFor DriverFreshExits.driver (snapshot k) argv j1 ∧
    DriverFreshExits.branch (snapshot k) cold j1 .caller = .proceed false := by
  have h : Scope (snapshot k) argv := DriverUnifiedScope.inhabited k
  have apart : ∀ p, cold.cache = some p → p ∉ paths := by
    intro p eq
    cases Option.some.inj (show some "/cache/out" = some p from eq)
    decide
  exact ⟨h,hands h,(fresh h cold (cacheMiss h cold apart)).2 .caller⟩

theorem distinct {i j : InputKind} (ne : i ≠ j) : snapshot i ≠ snapshot j := by
  intro equal
  exact ne ((DriverUnifiedScope.recognized i).symm.trans
    ((congrArg DriverUnifiedScope.classify equal).trans (DriverUnifiedScope.recognized j)))

theorem stops :
    .call Call.bind false ∈ bindFailure ∧
    .call Call.undefined false ∉ bindFailure ∧
    .call Call.bind true ∈ undefinedFailure ∧
    .call Call.undefined false ∈ undefinedFailure ∧
    .call Call.extent true ∉ undefinedFailure ∧
    .call Call.undefined true ∈ success ∧ .call Call.identify true ∈ success ∧
    .call Call.again true ∉ success ∧ .call Call.binEarly true ∉ success := by decide

variable {T : Types} {ε G P R D L : Type} {r : Sites T ε G P R D L} {pop : P}
  {c : Calls T} {fs : T.Files} {args : T.Args}

/-- A success cannot be obtained by erasing an error from one of the
two gates. Conversely the successful trace must leave bytes. -/
theorem accepted (run : Observed c fs args r pop) :
    (r.run fs args).toOption.isSome = true ↔
      ∃ a d, r.bind pop = .ok a ∧ r.diagnose pop a = .ok d := by
  obtain ⟨ok,events,t,_,_,_,result,has,which⟩ := run
  rw [result]
  unfold Outcome at which
  cases b : r.bind pop with
  | error e =>
    rw [b] at which
    simp [which.1]
  | ok a =>
    rw [b] at which
    cases d : r.diagnose pop a with
    | error e =>
      simp [d] at which
      simp [which.1,d]
    | ok u =>
      simp [d] at which
      simp [which.1,has which.1,d]

/-- No obligation for a writer can be recovered from either refusal.
The second error requires a successful bind of that same resolution. -/
theorem noWriter {x us} (p : Prepared c x us)
    (failure : (∃ e, r.bind pop = .error e) ∨
      ∃ a e, r.bind pop = .ok a ∧ r.diagnose pop a = .error e) :
    ReachedOutput r pop p := by
  intro a bound d checked
  rcases failure with ⟨e,bad⟩ | ⟨a',e,b,err⟩
  · rw [bad] at bound; cases bound
  · cases Except.ok.inj (b.symm.trans bound)
    rw [err] at checked; cases checked

/-- An unaccounted failure after both gates contradicts the observation,
even if the reference imposes no acceptance obligation. -/
theorem laterError {a d e} (bound : r.bind pop = .ok a) (check : r.diagnose pop a = .ok d)
    (bad : r.run fs args = .error e) : ¬ Observed c fs args r pop := by
  intro run
  have ok := (accepted run).mpr ⟨a,d,bound,check⟩
  rw [bad] at ok
  cases ok

#print axioms eligible
#print axioms distinct
#print axioms stops
#print axioms accepted
#print axioms noWriter
#print axioms laterError
end LinkReference.Equivalence.DriverProductionObserve
