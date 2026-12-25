import LinkSharedCommand

/-! The reference keeps this link in its freestanding stages, and the finishing stage leaves both files as they are. -/
namespace LinkShared.Run
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
reach settle stagesOf readBundle Bundle from LinkReferenceStaticLink in LinkReference.StaticLink

def st (r : ResultOf (ScriptSource.State × Option String)) : ScriptSource.State := match r with | .ok s => s.1 | .error _ => {}
computed src : ScriptSource.State := st ((j1.read : Snapshot _).run files)
theorem suits : ((System.suits j1 : Snapshot Bool).run files) = .ok false := by
  have h : ((System.suits j1 : Snapshot Bool).run files).toOption = some false := by decide +kernel
  cases e : (System.suits j1 : Snapshot Bool).run files with
  | error _ => rw [e] at h; cases h
  | ok b => rw [e] at h; cases h; rfl
noncomputable def reading : ResultOf (List Bundle × LinkFinish.Inputs) := ((src.files.mapM (readBundle (some j1.finish) true)).run {} : Snapshot _).run files
noncomputable def known : LinkFinish.Inputs := match reading with | .ok x => x.2 | .error _ => {}
theorem quiet : (known.stage j1.finish).idle = true := by decide +kernel
noncomputable def bundles : List Bundle := match reading with | .ok x => x.1 | .error _ => []
theorem reads : reading = .ok (bundles,known) := by kernel_rfl
theorem staged : stagesOf true bundles = [.required [.object first,.object second]] := by kernel_rfl
theorem noted : known.note j1.finish = .ok none := by kernel_rfl
theorem sources : (j1.read : Snapshot _).run files = .ok (src,none) := by kernel_rfl
theorem alright : j1.refuse Command.loaderSettings = .ok () := by kernel_rfl
theorem gathers : (StaticLink.gathered src.files : Snapshot _).run files = .ok () := by kernel_rfl

end LinkShared.Run
