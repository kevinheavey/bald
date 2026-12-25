import SystemExampleWrite

/-! The headers and the rest of the file. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
reach body directory fileHeader segmentTable from SystemLinkWrite in SystemLink.Image
theorem bodies : body image = .ok inner := by rw [filled_is,loaded_is,← inner_is]; rfl
evaluated lead : ByteArray := fileHeader image (directory image).2 ++ segmentTable image
evaluated tail : ByteArray := (directory image).1
evaluated headed : ResultOf ByteArray := Patch.put inner 0 lead
evaluated own : ByteArray := bytesOf headed ++ tail
end SystemExample
