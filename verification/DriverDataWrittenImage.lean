import DriverDataSplitLayout
import SystemExampleWrites

/-! Write the prepared image for the data definition of f. The sparse bytes include the ELF directory. -/
section
reach directory from SystemLinkWrite in SystemLink.Image
private abbrev outputDirectory := directory
end

namespace LinkReference.Equivalence.DriverGnuDomain.DataWritten
open LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DataSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

reach body fileHeader segmentTable from SystemLinkWrite in SystemLink.Image
open SystemExample (filled_is bytesOf write_plain)
evaluated loaded : ResultOf ByteArray := SystemExample.filled image
evaluated inner : ByteArray := bytesOf loaded
theorem bodies : body image = .ok inner := by rw [filled_is,loaded_is,← inner_is]; rfl
-- The header needs the directory offset and the tail needs its bytes.
-- Evaluate the directory once and project both from that result.
evaluated directoryData : ByteArray × Nat := outputDirectory image
evaluated headBytes : ByteArray := fileHeader image directoryData.2 ++ segmentTable image
noncomputable abbrev lead : ByteArray := headBytes
theorem lead_is : fileHeader image (outputDirectory image).2 ++ segmentTable image = lead := by
  rw [directoryData_is]; exact headBytes_is
noncomputable abbrev tail : ByteArray := directoryData.1
theorem tail_is : (outputDirectory image).1 = tail := congrArg Prod.fst directoryData_is
evaluated headed : ResultOf ByteArray := Patch.put inner 0 lead
evaluated own : ByteArray := bytesOf headed ++ tail
evaluated hasIt : Bool := image.layout.has ".eh_frame_hdr"
theorem writes : image.write = .ok own := by
  rw [write_plain image (hasIt_is.trans rfl) bodies]
  have header := lead_is
  have rest := tail_is
  unfold outputDirectory at header rest
  rw [header,headed_is,rest]
  exact congrArg Except.ok own_is

#print axioms writes

end LinkReference.Equivalence.DriverGnuDomain.DataWritten
