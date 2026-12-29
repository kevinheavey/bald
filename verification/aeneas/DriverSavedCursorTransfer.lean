import DriverSavedCursorData
import DriverResolutionState

/-! Keep the cursor and workload through the mutable calls between
resolve_finish and diagnosis. A section restoration can silence a row.
No preservation of a missing reference is inferred from this footprint. -/
open Aeneas Aeneas.Std bald_undefined_diagnose
namespace LinkReference.Equivalence.DriverSavedCursor
open DriverProductionRefusal DriverRefusalReturns DriverResolutionState
variable {δ : Type} [Foreign δ] {j : Job δ}
set_option maxHeartbeats 1200000

private theorem loud {a b : Output δ} (changed : OrdinaryWrite a b)
    (l : ¬ DriverPositiveDiag.Quiet b) : a = b := by
  rcases changed with (rfl | ⟨_,rfl⟩) | (rfl | ⟨_,s,v,rfl⟩)
  all_goals first | rfl | exact False.elim (l (by simp [DriverPositiveDiag.Quiet]))

def Through (j : Job δ) : Prop :=
  ∀ (allocate print : Bool) (finish : BinderCalls δ) (calls : ProjectedCalls δ)
    (aliased restored : bald_undefined_diagnose.bald_resolve_types.Resolution (σ := δ)),
    j.res.has_common = false →
    finish.default_bounds j.res = j.res →
    finish.apply_common_provides j.res = j.res →
    finish.install j.res = j.res →
    calls.discarded_alias_values j.args j.res = some aliased →
    Writes AliasWrite j.res aliased →
    (allocate = true → calls.discard_common j.args aliased = some aliased) →
    calls.check_script_discarded_references j.args false (some none) aliased = some restored →
    Writes RestoreWrite aliased restored →
    calls.bind j.args restored = some restored →
    calls.check j.args none restored = some () →
    j.args.ld_lld = false → j.args.shared = false → j.args.script = none → j.args.gc_sections = false →
    fromBinder allocate print finish calls j.args j.res = some restored ∧
    restored.undefined = j.res.undefined ∧ restored.undefined_tail = j.res.undefined_tail ∧
    restored.globals.val.length = j.res.globals.val.length ∧
    indices { j with res := restored } = indices j ∧ Work { j with res := restored }

theorem through (w : Work j) : Through j := by
  intro allocate print finish calls a r clear bounds provides install aliasCall aliases common
    referenceCall references dynamic lto gnu exe script gc
  obtain ⟨arrived,writes,_⟩ := afterFinish allocate print calls j.args j.res a r clear
    aliasCall aliases common referenceCall references dynamic lto gnu exe script gc
  have ids : r.undefined = j.res.undefined := congrArg (fun x => x.undefined) writes.rest
  have tail : r.undefined_tail = j.res.undefined_tail :=
    congrArg (fun x => x.undefined_tail) writes.rest
  have same : indices { j with res := r } = indices j := by
    simp only [indices,ids,tail,writes.size]
  refine ⟨Option.bind_eq_some_iff.mpr ⟨j.res,finishResult finish j.res bounds provides install,arrived⟩,
    ids,tail,writes.size,same,⟨?_,by rw [same]; exact w.unique,?_⟩⟩
  · simp only [ids,writes.size]
    exact w.valid
  · intro k g pos l
    obtain ⟨old,atOld,e⟩ := writes.slot k g pos
    cases loud e l
    obtain ⟨v,c,unique⟩ := w.ordinary k g atOld l
    refine ⟨v,c,?_⟩
    intro i y atY ly
    obtain ⟨x,atX,ch⟩ := writes.slot i y atY
    cases loud ch ly
    exact unique i y atX ly

#print axioms through
end LinkReference.Equivalence.DriverSavedCursor
