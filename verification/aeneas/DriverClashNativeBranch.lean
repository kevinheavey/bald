import DriverClashNativePath
import DriverClashNativePayload

/-! Correspondence of the error case of Except.bind with the two
translated Result question marks. No law on a successful continuation. -/
namespace LinkReference.Equivalence.DriverClashNative
open Aeneas Aeneas.Std
open bald_resolve_shard_state.bald_args_diagnostics (ResolveError)

variable {ε R A : Type}

def rust : Except ε R → core.result.Result R ε
  | .ok v => .Ok v
  | .error e => .Err e

def question (v : core.result.Result R ε) (next : R → Except ε A) :
    Result (core.result.Result A ε) := do
  let c ← core.result.Result.Insts.CoreOpsTry.branch v
  match c with
  | .Continue a => .ok (rust (next a))
  | .Break rest =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      A (core.convert.FromSame ε) rest

theorem agrees (v : Except ε R) (next : R → Except ε A) :
    question (rust v) next = .ok (rust (v.bind next)) := by
  cases v <;> simp [question,rust,Except.bind,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def through (v : Except ε R) (body : R → Except ε R) (later : R → Except ε A) :=
  question (rust v) body >>= fun x => question x later

theorem residual (render : List ResolveError → Bool → String) (resolution : String → ε)
    (cont : Unit → Except ε R) (body : R → Except ε R) (later : R → Except ε A)
    {msg} {sent : List ResolveError} (delivered : msg = some (false,sent)) :
    finishPath ∧ bindPath ∧ runPath ∧
    through (report render resolution cont msg) body later =
      .ok (.Err (resolution (render sent false))) := by
  refine ⟨finishChecked,bindChecked,runChecked,?_⟩
  rw [through,agrees,delivered]
  simp [report,Except.bind,agrees]
  rfl

#print axioms agrees
#print axioms residual
end LinkReference.Equivalence.DriverClashNative
