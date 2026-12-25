import SystemExportImage
import SystemImportWrite

/-! The loaded part of the file, as pieces over zeros. -/
namespace SystemExport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
sparse_writer filled
noncomputable def image : SystemLink.Image := match built with | .ok x => x | .error _ => {plan := plan,tables := default,layout := default,callAt := {},resolverAt := {},copyOffsets := #[]}
evaluated loaded : ResultOf ByteArray := filled image
noncomputable def bytesOf : ResultOf ByteArray → ByteArray | .ok b => b | .error _ => .empty
evaluated inner : ByteArray := bytesOf loaded
end SystemExport
