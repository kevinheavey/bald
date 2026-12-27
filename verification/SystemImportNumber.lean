import SystemImportWrites
import VerifiedSparseNumber

/-! The file as one number. -/
namespace SystemImport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SparseFile
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

-- The public rows_is and packed_is equations mention these private names.
private def compress (ws : List (Nat × ByteArray)) := VerifiedSparseNumber.compress ws
private def pack (ws : List (Nat × Nat × Nat)) : Nat := VerifiedSparseNumber.pack ws
open scoped VerifiedSparseNumber in
numbered_file own 13440
end SystemImport
