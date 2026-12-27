import SystemExportWrites
import VerifiedSparseNumber

/-! The file as one number. -/
namespace SystemExport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SparseFile
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

open scoped VerifiedSparseNumber in
numbered_file own 13408
end SystemExport
