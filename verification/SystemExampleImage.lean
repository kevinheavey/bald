import SystemExamplePlan

/-! The layout. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
evaluated tabled : ResultOf SystemLink.Tables := SystemLink.tables plan
evaluated built : ResultOf SystemLink.Image := SystemLink.Image.build plan
noncomputable def imageOf : ResultOf SystemLink.Image → Option SystemLink.Image | .ok p => some p | .error _ => none
end SystemExample
