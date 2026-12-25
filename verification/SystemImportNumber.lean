import SystemImportWrites
import SparseNumber

/-! The file as one number. -/
namespace SystemImport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SparseFile
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
numbered_file own 13440
end SystemImport
