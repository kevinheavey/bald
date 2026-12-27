import DriverBoundLayoutReturn
import DriverProductionRefusalRoot
import DriverProductionObserveCalls

/-! The two input equations of DriverProductionObserve.Output. The
resolver supplies one Job after any alias edits. Resolution is mutable
during diagnosis but the population is shared. Do not infer either
equation from the unit-valued LinkRoutes.undefined. -/
namespace LinkReference.Equivalence.DriverBoundLayout
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverProductionObserve

variable {δ α ε G P L : Type} [Foreign δ] [SharedTypes.Foreign α] [Calls δ]
  {i : Between}

/-- Specialize only the observations at this cut. The native binder,
the original population reader and all later procedures remain the
caller's. The same conversion of opaque names serves both sides. -/
def install (names : Names δ α) (failure : Observation anyhow.Error → ε)
    (s : Sites (stages i α).types ε G P (Job δ) (Job δ × P) L) :=
  { s with
    binding := project names
    diagnose := handoff failure
    postBinding := fun d => project names d.1
    postObjects := fun d => s.objects d.2 }

variable (names : Names δ α) (failure : Observation anyhow.Error → ε)
  (s : Sites (stages i α).types ε G P (Job δ) (Job δ × P) L)
  {pop : P} {j : Job δ} {d : Job δ × P}

/-- Directly usable as Output.binding and Output.objects after intake
has identified the objects in the population. -/
theorem equations {us}
    (intake : s.objects pop = us)
    (diagnosed : (install names failure s).diagnose pop j = .ok d) :
    let r := install names failure s
    r.postBinding d = r.binding j ∧ r.postObjects d = us := by
  obtain ⟨same,kept,_⟩ := fields names (show handoff failure pop j = .ok d from diagnosed)
  exact ⟨same,(congrArg s.objects kept).trans intake⟩

/-- This is the pair of fields for the population in
DriverProductionObserve.Entry, with the binder equation of Gates.
The successful table binding is a consequence, not an extra input. -/
theorem output {c : LinkRoutes.Calls (stages i α).types} {x}
    {p : DriverProductionObserve.Prepared c x (s.objects pop)}
    (bound : c.bind x (s.objects pop) p.dropped p.winners =
      (s.bind pop).toOption.map (project names))
    (produced : s.bind pop = .ok j)
    (diagnosed : (install names failure s).diagnose pop j = .ok d) :
    let r := install names failure s
    r.postBinding d = r.binding j ∧ r.postObjects d = s.objects pop ∧
    c.bind x (s.objects pop) p.dropped p.winners = some (r.postBinding d) ∧
    d.1.res.file_globals = j.res.file_globals ∧ d.1.res.globals = j.res.globals ∧
    ∃ back, j.call = ok (.Ok (),d.1.res,back) ∧ back d.1.res = j.res := by
  obtain ⟨same,kept,_,gs,rows,called⟩ := fields names
    (show handoff failure pop j = .ok d from diagnosed)
  refine ⟨same,congrArg s.objects kept,?_,rows,gs,called⟩
  rw [bound,produced]
  exact congrArg some same.symm

/-- The original pre-diagnostic table agreement still describes the
job consumed after the call. This includes both the symbol and section
arrays at each occurrence. The diagnostic catalog's Origin is opaque. -/
theorem aligned {a : BaldStage.Program α}
    (same : Projection a j) (ran : handoff failure pop j = .ok d) :
    Projection a d.1 := by
  obtain ⟨_,_,call,rfl⟩ := returned.mp ran
  obtain ⟨_,_,_,_,_,rfl,_⟩ := footprint call
  exact ⟨same.gc,same.fixed,same.exe,same.files,same.slot,same.numbers,same.size,same.globals,same.kept⟩

/-- A stale replacement at the post-diagnostic site cannot be obtained
from another successful call on the population, even if all ranks agree. -/
theorem unique {other : Job δ} {later : Job δ × P}
    (one : s.bind pop = .ok j) (two : s.bind pop = .ok other)
    (first : (install names failure s).diagnose pop j = .ok d)
    (second : (install names failure s).diagnose pop other = .ok later) :
    j = other ∧ d = later := by
  have eq := Except.ok.inj (one.symm.trans two)
  subst other
  exact ⟨rfl,Except.ok.inj (first.symm.trans second)⟩

#print axioms equations
#print axioms output
#print axioms aligned
#print axioms unique
end LinkReference.Equivalence.DriverBoundLayout
