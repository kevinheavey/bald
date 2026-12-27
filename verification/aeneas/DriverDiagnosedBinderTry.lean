import DriverResolutionState

/-! The two question marks around resolve_finish. The successful
projection continueOk has no error payload. Keep the Rust residual
separately, including the From<T> for T conversion at both returns. -/
namespace LinkReference.Equivalence.DriverDiagnosedBinder
open Aeneas Aeneas.Std Result Aeneas.Control Control_bald_elf_finish_resolution
open bald_undefined_diagnose.DriverResolutionState (instructions)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem breaks :
    (fn_bind.toList[34]?.join.map Block.exit) = some (.switch (.variant "_29")
      [("core::ops::control_flow::ControlFlow::Continue",35),
       ("core::ops::control_flow::ControlFlow::Break",129)] none) ∧
    instructions fn_bind.toList 129 =
      [.assign "_80" "move (_29 as variant core::ops::control_flow::ControlFlow::Break)._0",
       .assign "_81" "move _80",
       .call "_0" "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual<bald_resolve_types::Resolution<'4503>, anyhow::Error, anyhow::Error>[core::convert::{impl core::convert::From<T> for T}<anyhow::Error>](move _81)"] ∧
    (fn_run.toList[144]?.join.map Block.exit) = some (.switch (.variant "_291")
      [("core::ops::control_flow::ControlFlow::Continue",145),
       ("core::ops::control_flow::ControlFlow::Break",153)] none) ∧
    instructions fn_run.toList 153 =
      [.assign "_297" "move (_291 as variant core::ops::control_flow::ControlFlow::Break)._0",
       .assign "_298" "move _297",
       .call "_0" "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual<bald_elf_finish_resolution::resolution::ResolutionOutput<'9030>, anyhow::Error, anyhow::Error>[core::convert::{impl core::convert::From<T> for T}<anyhow::Error>](move _298)"] := by
  simp only [fn_bind,fn_run,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl⟩

variable {A B E : Type}

/-- None means a missing normal-path projection, never a Rust error.
Use the translated Try and FromResidual adapters, leaving the error
type polymorphic so payload preservation is observable. -/
def attempt (value : core.result.Result A E)
    (next : A → Result (Option (core.result.Result B E))) :
    Result (Option (core.result.Result B E)) := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch value
  match cf with
  | .Continue x => next x
  | .Break residual =>
    let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      B (core.convert.FromSame E) residual
    ok (some err)

def both (resolve : Result (core.result.Result A E))
    (body : A → Option (core.result.Result A E))
    (later : A → Result (Option (core.result.Result B E))) :
    Result (Option (core.result.Result B E)) := do
  let value ← resolve
  let result ← attempt value (fun x => ok (body x))
  match result with
  | none => ok none
  | some returned => attempt returned later

theorem propagate (e : E) (body : A → Option (core.result.Result A E))
    (later : A → Result (Option (core.result.Result B E))) :
    both (ok (.Err e)) body later = ok (some (.Err e)) ∧
    (∀ x, body x = some (.Err e) → both (ok (.Ok x)) body later = ok (some (.Err e))) := by
  constructor
  · simp [both,attempt,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  intro x hit
  simp [both,attempt,core.result.Result.Insts.CoreOpsTry.branch,hit,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem proceed (x y : A) (body : A → Option (core.result.Result A E))
    (later : A → Result (Option (core.result.Result B E))) (h : body x = some (.Ok y)) :
    both (ok (.Ok x)) body later = later y := by
  simp [both,attempt,core.result.Result.Insts.CoreOpsTry.branch,h]

#print axioms breaks
#print axioms propagate
#print axioms proceed
end LinkReference.Equivalence.DriverDiagnosedBinder
