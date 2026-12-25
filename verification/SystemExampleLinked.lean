import SystemExampleAudit

/-! The Lean linker plans, writes and accepts the file. That its last stage, which adds section names and symbols, succeeds is not proved yet. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run LinkReference.Equivalence
open SystemLink.Meaning
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
theorem builds : SystemLink.Image.build plan = .ok image := by
  rw [built_is]; unfold image built; rfl
theorem plans : SystemLink.Plan.scan fate.options fate.link atoms.toArray = .ok plan := by rw [scanned_is,← plan_is]; rfl
theorem earlies : SystemLink.early fate atoms = .ok () := by rw [early__is]; rfl
theorem prepare_ok {o : SystemLink.Options} {inputs : List SystemLink.Input} {f g : SystemLink.Fate} {n : Std.HashMap String Nat}
    {xs : List SystemLink.Atom} {p : SystemLink.Plan} {x : SystemLink.Image} (a : SystemLink.settleNames o inputs = .ok (f,n))
    (b : SystemLink.trim inputs f n = .ok (g,xs)) (c : SystemLink.early g xs = .ok ()) (d : SystemLink.Plan.scan g.options g.link xs.toArray = .ok p)
    (e : SystemLink.Image.build p = .ok x) (place : (o.orphans == .refuse) = false) : SystemLink.prepare o inputs = .ok x := by
  unfold SystemLink.prepare
  simp only [a,b,c,d,e,place,bind,Except.bind,Bool.false_eq_true,ite_false,pure,Except.pure]
theorem emit_ok {x : SystemLink.Image} {b : ByteArray} (w : x.write = .ok b) (a : (x.audit b).toOption.isSome = true) : x.emit = .ok b := by
  unfold SystemLink.Image.emit
  cases h : x.audit b with
  | error e => rw [h] at a; cases a
  | ok y => simp only [w,h,bind,Except.bind,pure,Except.pure]
theorem prepares : SystemLink.prepare o1 inputs = .ok image := prepare_ok settles trims earlies plans builds (by kernel_rfl)
theorem emits_ : image.emit = .ok own := emit_ok writes (file_is ▸ audited)
end SystemExample
