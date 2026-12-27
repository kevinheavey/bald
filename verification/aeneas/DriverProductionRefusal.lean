import DriverProductionRefusalRun
import DriverProductionMissingStage

/-! Project a returning diagnostic at one reached program. Keep the existing
guard on unsupported inputs, translation failures and divergence. In those
cases no conclusion follows about the diagnostic or about link success. -/
namespace LinkReference.Equivalence.DriverProductionRefusal
open DriverProductionMissing
open bald_undefined_diagnose
variable {σ : Type} [Foreign σ] [Calls σ] {i : Between}

abbrev Read (i : Between) (σ : Type) [Foreign σ] :=
  LinkRoutes.Program i.types → Option (Job σ)

variable (c : LinkRoutes.Calls i.types) (read : Read i σ) (x : LinkRoutes.Program i.types)

def guardAt := c.undefined x.settings x.files x.binding x.live

def run := route (guardAt c x) (observe (read x))

/-- Only the undefined guard is replaced. The program passed to the
projection is reconstructed from the very arguments of that guard. -/
def connect := withDiagnostic c (run c read)

theorem sameInputs (fs xs) :
    LinkRoutes.Stage.inputs (connect c read) fs xs = LinkRoutes.Stage.inputs c fs xs :=
  inputs (run c read)

/-- For an independently supplied Calls record, the projection contract
is local to x. It covers both possible Rust answers. -/
def Wired : Prop :=
  ∀ r, observe (read x) = .returned r → guardAt c x = finish r

theorem connected : Wired (connect c read) read x := by
  intro r h
  change finish (route (guardAt c x) (observe (read x))) = finish r
  rw [h]
  cases r <;> rfl

theorem fallback (no : ∀ r, observe (read x) ≠ .returned r) :
    guardAt (connect c read) x = guardAt c x := by
  change finish (route (guardAt c x) (observe (read x))) = _
  cases h : observe (read x) with
  | returned r => exact absurd h (no r)
  | _ => cases guardAt c x <;> rfl

variable {c read x} {fs : CoreLink.Files} {xs : List String} {j : Job σ}

/-- An error tagged as coming from this job is equivalent to a completed
inner Rust error. A fallback rejection cannot establish it. -/
theorem rustError (atJob : read x = some j) (e) :
    run c read x = .error (some e) ↔ ∃ after back, j.call = Aeneas.Std.Result.ok (.Err e,after,back) := by
  rw [run,payload_iff,atJob,error_iff]

/-- A reached PC32 error on the constructed calls. The selection premise
refers to the unmodified prefix. Neither it nor Returns assumes refusal. -/
theorem reached (sel : LinkRoutes.Stage.inputs c fs xs = some x)
    (atJob : read x = some j) (hit : Hit j) (ran : j.Returns) :
    (∃ e, run c read x = .error (some e)) ∧
    (connect c read).undefined x.settings x.files x.binding x.live = none ∧
    (driven (connect c read)).link fs xs = none := by
  obtain ⟨e,err⟩ := hit.error ran
  have bad : run c read x = .error (some e) :=
    (payload_iff _ _ _).mpr (by rw [atJob]; exact err)
  exact ⟨⟨e,bad⟩,reachedError (run := run c read) sel ⟨some e,bad⟩⟩

/-- The same local contract also suffices for existing calls, without
requiring that they agree with the adapter on any other input. -/
theorem refusal (sel : LinkRoutes.Stage.inputs c fs xs = some x)
    (wire : Wired c read x) (atJob : read x = some j) (hit : Hit j) (ran : j.Returns) :
    c.undefined x.settings x.files x.binding x.live = none ∧ (driven c).link fs xs = none := by
  obtain ⟨e,err⟩ := hit.error ran
  have same := wire (.error e) (by rw [atJob]; exact err)
  exact ⟨same,linkNone sel same⟩

/-- The guard passes. The slot scan and every subsequent operation can
still fail. This also applies to the adapter via connected. -/
theorem passes (wire : Wired c read x) (atJob : read x = some j) (clear : Clear j) :
    c.undefined x.settings x.files x.binding x.live = some () ∧
    (driven c).scan x = LinkRoutes.Stage.slots c x (LinkRoutes.Stage.last c x) := by
  have yes : c.undefined x.settings x.files x.binding x.live = some () :=
    wire (.ok ()) (by rw [atJob]; exact clear.success)
  exact ⟨yes,by simp [driven,yes]; rfl⟩

#print axioms sameInputs
#print axioms connected
#print axioms fallback
#print axioms rustError
#print axioms reached
#print axioms refusal
#print axioms passes
end LinkReference.Equivalence.DriverProductionRefusal
