import SystemExampleWrite

/-! The headers and the rest of the file. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
reach body directory fileHeader segmentTable from SystemLinkWrite in SystemLink.Image
theorem bodies : body image = .ok inner := by rw [filled_is,loaded_is,← inner_is]; rfl
-- The header needs the directory offset and the tail needs its bytes.
-- Evaluate the directory once and project both from that result.
evaluated directoryData : ByteArray × Nat := directory image
evaluated headBytes : ByteArray := fileHeader image directoryData.2 ++ segmentTable image
noncomputable abbrev lead : ByteArray := headBytes
theorem lead_is : fileHeader image (directory image).2 ++ segmentTable image = lead := by
  rw [directoryData_is]; exact headBytes_is
noncomputable abbrev tail : ByteArray := directoryData.1
theorem tail_is : (directory image).1 = tail := congrArg Prod.fst directoryData_is
evaluated headed : ResultOf ByteArray := Patch.put inner 0 lead
evaluated own : ByteArray := bytesOf headed ++ tail
end SystemExample
