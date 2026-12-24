import LinkDispatchAux
import LinkDispatchResult

open Aeneas Aeneas.Std Result bald_output_apply_util
open LinkLayout LinkRepair.Extracted LinkReference.Fresh
open Direct Direct.bald_input_types
namespace LinkReference.Dispatch
set_option maxRecDepth 16384
set_option maxHeartbeats 9000000
set_option linter.concreteInstances false
theorem pc32Body (i : ApplyInput) (s : Buffer) (a base off : Std.U64)
    (value : i.symbol = UScalar.hcast .I64 a)
    (place : i.place = UScalar.hcast .I64 (core.num.U64.wrapping_add base off))
    (present : FilePresent i) (nodyn : i.layout.dynamic = none)
    (shared : i.layout.shared = false) (static : i.shared_dyn = none)
    (branches : i.branch_routes = none) :
    basic.apply false s i .PcRelative32 =
      respond s .range (relative32 s i.off a i.addend base off) := by
  have here : basic.loader_fills i = ok false := by
    simp only [basic.loader_fills, shared, Bool.false_eq_true, ↓reduceIte]
  have target : basic.branch_target i = ok i.symbol := by
    simp only [basic.branch_target, noPlt i present nodyn, noPreemption i _ static,
      core.option.Option.unwrap_or, ite_self, lift, bind_ok]
  have straight : basic.threaded_jump i i.symbol = ok none := by
    simp only [basic.threaded_jump, branches, core.option.Try.branch,
      core.option.FromResidual.from_residual, ite_self, lift, bind_ok]
  rw [value] at target straight
  obtain ⟨r,checked,_⟩ := returns (Fresh.relative a i.addend base off)
  simp only [basic.apply, here, target, straight, Bool.false_eq_true, ↓reduceIte, bind_ok,
    place, relative32, checked]
  cases r with
  | Ok _ => simp [respond32]
  | Err _ => simp [rangeError,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,respond,reply]

end LinkReference.Dispatch
