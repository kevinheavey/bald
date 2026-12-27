import LinkSharedSuits

/-! The finishing stage of the reference leaves both files as they are. -/
namespace LinkShared.Run
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
reach settle stagesOf readBundle Bundle from LinkReferenceStaticLink in LinkReference.StaticLink

noncomputable def reading : ResultOf (List Bundle × LinkFinish.Inputs) := ((src.files.mapM (readBundle (some j1.finish) true)).run {} : Snapshot _).run files
noncomputable def known : LinkFinish.Inputs := match reading with | .ok x => x.2 | .error _ => {}
noncomputable def bundles : List Bundle := match reading with | .ok x => x.1 | .error _ => []

-- Check the four observations together so the kernel can share the reduction of reading.
private theorem observations :
    ((known.stage j1.finish).idle, reading, stagesOf true bundles, known.note j1.finish) =
    (true, .ok (bundles,known), [.required [.object first,.object second]], .ok none) := by kernel_rfl

theorem quiet : (known.stage j1.finish).idle = true :=
  congrArg (·.1) observations
theorem reads : reading = .ok (bundles,known) :=
  congrArg (·.2.1) observations
theorem staged : stagesOf true bundles = [.required [.object first,.object second]] :=
  congrArg (·.2.2.1) observations
theorem noted : known.note j1.finish = .ok none :=
  congrArg (·.2.2.2) observations
theorem sources : (j1.read : Snapshot _).run files = .ok (src,none) := by kernel_rfl
theorem alright : j1.refuse Command.loaderSettings = .ok () := by kernel_rfl
theorem gathers : (StaticLink.gathered src.files : Snapshot _).run files = .ok () := by kernel_rfl

end LinkShared.Run
