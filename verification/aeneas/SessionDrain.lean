import LtoSessionWire

/-! An isolated LTO worker reads every frame of a batch, but stops asking the
linker about them after its first refusal. -/
open Aeneas Aeneas.Std Result bald_lto_session_wire
namespace SessionDrain
variable {T E I F : Type}

/-- The iterator yields `frames`, then ends or fails to read one more. -/
inductive Frames (it : core.iter.traits.iterator.Iterator I (core.result.Result T E)) :
    I → List T → Option E → Prop
  | finish {i j} : it.next i = ok (none,j) → Frames it i [] none
  | broken {i j e} : it.next i = ok (some (.Err e),j) → Frames it i [] (some e)
  | frame {i j x rest last} : it.next i = ok (some (.Ok x),j) → Frames it j rest last → Frames it i (x :: rest) last

/-- What the claims return, in order. Nothing is known about a claim made
after a refusal, so a proof that uses this shows that there is none. -/
inductive Replies (claim : core.ops.function.FnMut F T (core.result.Result Unit E)) :
    F → List T → core.result.Result Unit E → Prop
  | finish {f} : Replies claim f [] (.Ok ())
  | accepted {f g x rest reply} : claim.call_mut f x = ok (.Ok (),g) → Replies claim g rest reply →
      Replies claim f (x :: rest) reply
  | refused {f g x rest e} : claim.call_mut f x = ok (.Err e,g) → Replies claim f (x :: rest) (.Err e)

/-- A failure to read replaces any refusal. -/
def outcome (reply : core.result.Result Unit E) : Option E → core.result.Result Unit E
  | none => reply
  | some e => .Err e

variable (it : core.iter.traits.iterator.Iterator I (core.result.Result T E))
  (claim : core.ops.function.FnMut F T (core.result.Result Unit E))

/-- After a refusal the rest of the batch is still read, without a claim. -/
theorem rejected {i : I} {frames : List T} {last : Option E} (reads : Frames it i frames last) (e : E) (f : F) :
    drain_batch it claim (.Err e) i f = ok (outcome (.Err e) last) := by
  unfold drain_batch drain_batch_loop
  induction reads with
  | finish next =>
    rw [loop.eq_def]
    simp [drain_batch_loop.body,next,outcome]
  | broken next =>
    rw [loop.eq_def]
    simp [drain_batch_loop.body,next,outcome,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | frame next _ rest =>
    rw [loop.eq_def]
    simp [drain_batch_loop.body,next,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.is_ok]
    exact rest

theorem drained {i : I} {frames : List T} {last : Option E} {f : F} {reply : core.result.Result Unit E}
    (reads : Frames it i frames last) (told : Replies claim f frames reply) :
    drain_batch it claim (.Ok ()) i f = ok (outcome reply last) := by
  induction reads generalizing f with
  | finish next =>
    cases told
    unfold drain_batch drain_batch_loop
    rw [loop.eq_def]
    simp [drain_batch_loop.body,next,outcome]
  | broken next =>
    cases told
    unfold drain_batch drain_batch_loop
    rw [loop.eq_def]
    simp [drain_batch_loop.body,next,outcome,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | frame next more rest =>
    cases told with
    | accepted call told =>
      specialize rest told
      unfold drain_batch drain_batch_loop at rest ⊢
      rw [loop.eq_def]
      simp [drain_batch_loop.body,next,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.is_ok,call]
      exact rest
    | @refused _ g _ _ e call =>
      have rest := rejected it claim more e g
      unfold drain_batch drain_batch_loop at rest ⊢
      rw [loop.eq_def]
      simp [drain_batch_loop.body,next,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.is_ok,call]
      exact rest

#print axioms rejected
#print axioms drained
end SessionDrain
