import ApplyX86.Funs
import LinkFreshOperation

/-! Relate the complete translated dispatcher to the relocation kind, including
the Rust question mark's propagation of the error and returned slice. -/

open Aeneas Aeneas.Std Result
open LinkLayout LinkRepair.Extracted
namespace LinkReference.Dispatch
set_option linter.concreteInstances false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev Response := core.result.Result Bool Direct.anyhow.Error × Buffer

def route : Kind → Direct.basic.Kind
  | .abs64 => .Absolute64
  | .pc64 => .PcRelative64
  | .abs32 => .Absolute32
  | .signed32 => .Signed32
  | .pc32 | .plt32 => .PcRelative32
  | .size32 => .Size32
  | .size64 => .Size64
  | .abs8 => .Absolute8
  | .abs16 => .Absolute16
  | .pc8 => .PcRelative8
  | .pc16 => .PcRelative16
  | .literal => .Absolute64

private def propagate (v : Response) : Result Response := do
  let (r, dst) := v
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue b => ok (.Ok b, dst)
  | .Break e =>
    let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Bool (core.convert.FromSame Direct.anyhow.Error) e
    ok (err, dst)

private theorem finish_eq (m : Result Response) : (m >>= propagate) = m := by
  have eq : propagate = ok := by
    funext v
    rcases v with ⟨_ | _, _⟩ <;>
      simp [propagate, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rw [eq]
  exact Std.bind_pure m

theorem dispatch [Direct.Calls] (k : Kind) (ordinary : k ≠ .literal) (s : Buffer)
    (i : Direct.ApplyInput) (tag : i.rtype = code k) (inspect : Bool)
    (b : Bool) (test : bald_output_apply_util.field_fits s i.off (code k) = ok b) :
    Direct.apply inspect s i =
      if b then Direct.basic.apply inspect s i (route k) else ok (.Err .bounds, s) := by
  rw [Direct.apply,tag,test,bind_ok]
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte,
      Direct.bald_output_apply_x86_64_errors.reloc_err,bind_ok]
  | true =>
    cases k <;> first | contradiction | exact finish_eq _

end LinkReference.Dispatch
