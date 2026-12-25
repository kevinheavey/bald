import SystemExportOwn
import SystemImportWrites

/-! The Lean linker writes this file (`writes`). -/
namespace SystemExport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkReference.Equivalence
set_option maxRecDepth 100000
set_option cbv.maxSteps 100000000
reach body directory fileHeader segmentTable from SystemLinkWrite in SystemLink.Image
evaluated hasIt : Bool := image.layout.has ".eh_frame_hdr"
theorem writes : image.write = .ok own := by
  rw [SystemImport.write_plain image (hasIt_is.trans rfl) bodies,lead_is,headed_is,tail_is]
  exact congrArg Except.ok own_is
end SystemExport
