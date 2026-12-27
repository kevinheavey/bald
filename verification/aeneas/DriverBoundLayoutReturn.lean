import DriverBoundLayoutFrame
import DriverProductionRefusalRun

/-! Successor of the mutable call at resolution.rs:579. The files and
discard masks are shared borrows. Carry the population through the call,
including the origin and relocation data absent from the diagnostic view.
The post-state uses the forward return, not the lifetime writeback. -/
namespace LinkReference.Equivalence.DriverBoundLayout
open Aeneas Aeneas.Std Result bald_undefined_diagnose DriverProductionRefusal
variable {δ α P ε : Type} [Foreign δ] [SharedTypes.Foreign α]

def project (names : Names δ α) (j : Job δ) := binding names j.args j.res

variable [Calls δ]

/-- Only Rust success hands off a state. An outer panic or divergence
does not manufacture a Rust payload. The caller chooses its error view. -/
def handoff (failure : Observation anyhow.Error → ε) (pop : P) (j : Job δ) :
    Except ε (Job δ × P) :=
  match j.call.match with
  | .ok (.Ok (),after,_) => .ok ({ j with res := after },pop)
  | .ok (.Err e,_,_) => .error (failure (.returned (.error e)))
  | .vis (.fail e) _ => .error (failure (.failed e))
  | .div => .error (failure .diverged)

variable {failure : Observation anyhow.Error → ε} {pop : P} {j : Job δ} {d : Job δ × P}

theorem returned :
    handoff failure pop j = .ok d ↔
    ∃ after back, j.call = ok (.Ok (),after,back) ∧ d = ({ j with res := after },pop) := by
  unfold handoff
  cases j.call with
  | ret t =>
    obtain ⟨r,after,back⟩ := t
    cases r <;> simp [eq_comm]
  | vis eff k => cases eff; simp
  | div => simp

/-- Both projections, all global slots, the actual foreign file slice
and the returned population belong to the same call. No readiness or
pass-through assumption on the resolver is necessary. -/
theorem fields (names : Names δ α) (ran : handoff failure pop j = .ok d) :
    project names d.1 = project names j ∧ d.2 = pop ∧ d.1.args = j.args ∧
    d.1.res.globals = j.res.globals ∧ d.1.res.file_globals = j.res.file_globals ∧
    ∃ back, j.call = ok (.Ok (),d.1.res,back) ∧ back d.1.res = j.res := by
  obtain ⟨after,back,h,rfl⟩ := returned.mp ran
  obtain ⟨same,files,gs,restore,_⟩ := preserved names h
  exact ⟨same,rfl,rfl,gs,files,back,h,restore⟩

/-- In particular, the positive pilot's ready case supplies its own
return. The general fields theorem also handles nonempty candidates. -/
theorem ready (failure : Observation anyhow.Error → ε) (pop : P) (h : Clear j) :
    handoff failure pop j = .ok (j,pop) :=
  returned.mpr ⟨_,_,DriverPositiveDiag.serial h.required j.diagnostics j.res j.args
    h.gnu h.fixed h.exe h.empty h.ready,rfl⟩

/-- Reject a stale row even if the outer file count, row size and
all globals happen to agree. -/
theorem stale {f s : Nat}
    (changed : (d.1.res.file_globals.val[f]?.bind fun row => row.val[s]?) ≠
      (j.res.file_globals.val[f]?.bind fun row => row.val[s]?)) :
    handoff failure pop j ≠ .ok d := by
  intro ran
  obtain ⟨_,_,h,rfl⟩ := returned.mp ran
  obtain ⟨_,_,_,_,_,rfl,_⟩ := footprint h
  exact changed rfl

#print axioms returned
#print axioms fields
#print axioms ready
#print axioms stale
end LinkReference.Equivalence.DriverBoundLayout
