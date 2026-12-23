import AtomicWrite
import Straight

/-! Publication of a written file by exchange or rename. The operations are
arbitrary, and a theorem that does not mention one holds even if that one
panics, so the code does not run it. Destructors are outside the translation. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result
open bald_atomic_write
namespace PublishOnce

variable {F T E W R X C M : Type}

/-- A guard with this `disarm` and the trait's own publication. -/
def source (disarm : T → Result Unit) : RenameSource T where
  disarm := disarm
  publish_by_rename := fun I t r => RenameSource.publish_by_rename.default ⟨disarm,fun _ _ _ => fail .panic⟩ I t r

/-- If no temporary file could be made, its error comes back and nothing runs. -/
theorem uncreated (b : Bool) (S : RenameSource T) (iw : core.ops.function.FnOnce W F (core.result.Result Unit E × F))
    (ir : core.ops.function.FnOnce R Unit (core.result.Result Bool E)) (ix : core.ops.function.FnOnce X F (core.result.Result Unit E))
    (ic : core.ops.function.FnOnce C F T) (im : core.ops.function.FnOnce M T (core.result.Result Unit E))
    (e : E) (w : W) (r : R) (x : X) (c : C) (m : M) : publish b S iw ir ix ic im (.Err e) w r x c m = ok (.Err e) := by
  unfold publish
  simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]

/-- A failed write is never published. -/
theorem unwritten (b : Bool) (S : RenameSource T) (iw : core.ops.function.FnOnce W F (core.result.Result Unit E × F))
    (ir : core.ops.function.FnOnce R Unit (core.result.Result Bool E)) (ix : core.ops.function.FnOnce X F (core.result.Result Unit E))
    (ic : core.ops.function.FnOnce C F T) (im : core.ops.function.FnOnce M T (core.result.Result Unit E))
    (f f1 : F) (e : E) (w : W) (r : R) (x : X) (c : C) (m : M) (write : iw.call_once w f = ok (.Err e,f1)) :
    publish b S iw ir ix ic im (.Ok f) w r x c m = ok (.Err e) := by
  unfold publish
  simp [write,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]

/-- An exchange over a regular file publishes. The guard stays armed, since it now names the old file. -/
theorem exchanged (S : RenameSource T) (iw : core.ops.function.FnOnce W F (core.result.Result Unit E × F))
    (ir : core.ops.function.FnOnce R Unit (core.result.Result Bool E)) (ix : core.ops.function.FnOnce X F (core.result.Result Unit E))
    (ic : core.ops.function.FnOnce C F T) (im : core.ops.function.FnOnce M T (core.result.Result Unit E))
    (f f1 : F) (w : W) (r : R) (x : X) (c : C) (m : M) (write : iw.call_once w f = ok (.Ok (),f1))
    (regular : ir.call_once r () = ok (.Ok true)) (swap : ix.call_once x f1 = ok (.Ok ())) :
    publish true S iw ir ix ic im (.Ok f) w r x c m = ok (.Ok ()) := by
  unfold publish
  simp [write,regular,swap,core.result.Result.is_ok,core.result.Result.Insts.CoreOpsTry.branch]

/-- Only a successful rename disarms the guard. -/
def finish (disarm : T → Result Unit) (t : T) : core.result.Result Unit E → Result (core.result.Result Unit E)
  | .Ok _ => do disarm t; ok (.Ok ())
  | .Err e => ok (.Err e)

/-- Close the file, rename it and settle its guard. -/
def moved (disarm : T → Result Unit) (ic : core.ops.function.FnOnce C F T) (im : core.ops.function.FnOnce M T (core.result.Result Unit E))
    (f : F) (c : C) (m : M) : Result (core.result.Result Unit E) := do
  let t ← ic.call_once c f
  let r ← im.call_once m t
  finish disarm t r

private theorem by_rename (disarm : T → Result Unit) (im : core.ops.function.FnOnce M T (core.result.Result Unit E)) (t : T) (m : M) :
    (source disarm).publish_by_rename im t m = (do let r ← im.call_once m t; finish disarm t r) := by
  change RenameSource.publish_by_rename.default _ im t m = _
  unfold RenameSource.publish_by_rename.default
  refine congrArg (im.call_once m t >>= ·) (funext fun r => ?_)
  cases r <;> simp [finish,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]

/-- Without the exchange, a written file is closed and renamed. No check of the destination runs. -/
theorem ordinary (disarm : T → Result Unit) (iw : core.ops.function.FnOnce W F (core.result.Result Unit E × F))
    (ir : core.ops.function.FnOnce R Unit (core.result.Result Bool E)) (ix : core.ops.function.FnOnce X F (core.result.Result Unit E))
    (ic : core.ops.function.FnOnce C F T) (im : core.ops.function.FnOnce M T (core.result.Result Unit E))
    (f f1 : F) (w : W) (r : R) (x : X) (c : C) (m : M) (write : iw.call_once w f = ok (.Ok (),f1)) :
    publish false (source disarm) iw ir ix ic im (.Ok f) w r x c m = moved disarm ic im f1 c m := by
  unfold publish moved
  simp [write,by_rename,core.result.Result.Insts.CoreOpsTry.branch]

/-- If the destination is not a regular file or cannot be read, the file is renamed with no try at an exchange. -/
theorem irregular (disarm : T → Result Unit) (iw : core.ops.function.FnOnce W F (core.result.Result Unit E × F))
    (ir : core.ops.function.FnOnce R Unit (core.result.Result Bool E)) (ix : core.ops.function.FnOnce X F (core.result.Result Unit E))
    (ic : core.ops.function.FnOnce C F T) (im : core.ops.function.FnOnce M T (core.result.Result Unit E))
    (f f1 : F) (w : W) (r : R) (x : X) (c : C) (m : M) (write : iw.call_once w f = ok (.Ok (),f1))
    (seen : core.result.Result Bool E) (regular : ir.call_once r () = ok seen) (other : seen ≠ .Ok true) :
    publish true (source disarm) iw ir ix ic im (.Ok f) w r x c m = moved disarm ic im f1 c m := by
  unfold publish moved
  cases seen with
  | Ok b =>
    cases b with
    | true => exact absurd rfl other
    | false => simp [write,regular,by_rename,core.result.Result.Insts.CoreOpsTry.branch]
  | Err e => simp [write,regular,by_rename,core.result.Result.Insts.CoreOpsTry.branch]

/-- A failed exchange falls back to the rename, whatever its error. -/
theorem fallback (disarm : T → Result Unit) (iw : core.ops.function.FnOnce W F (core.result.Result Unit E × F))
    (ir : core.ops.function.FnOnce R Unit (core.result.Result Bool E)) (ix : core.ops.function.FnOnce X F (core.result.Result Unit E))
    (ic : core.ops.function.FnOnce C F T) (im : core.ops.function.FnOnce M T (core.result.Result Unit E))
    (f f1 : F) (e : E) (w : W) (r : R) (x : X) (c : C) (m : M) (write : iw.call_once w f = ok (.Ok (),f1))
    (regular : ir.call_once r () = ok (.Ok true)) (swap : ix.call_once x f1 = ok (.Err e)) :
    publish true (source disarm) iw ir ix ic im (.Ok f) w r x c m = moved disarm ic im f1 c m := by
  unfold publish moved
  simp [write,regular,swap,by_rename,core.result.Result.is_ok,core.result.Result.Insts.CoreOpsTry.branch]

#print axioms uncreated
#print axioms unwritten
#print axioms exchanged
#print axioms ordinary
#print axioms irregular
#print axioms fallback
end PublishOnce
