import WasmLinkTables
import WasmLinkValidProofs

/-! Decide whether the bytes of a file are a valid module. -/
namespace WasmLink
open CoreLink

/-- Whether a module has a data count section. `decode` drops that fact. -/
def counted (b : ByteArray) : Result Bool := do
  let parts ← Tables.frames.get (b.extract Tables.header.size b.size)
  return parts.any (·.1 == 12)

/-- A verdict on one file. -/
def checkFile (b : ByteArray) : Result Unit := do
  validate (← Tables.decode b) (← counted b)

/-- An accepted file holds a valid module. -/
theorem checkFile_exact : checkFile b = .ok () ↔
    ∃ m, Tables.decode b = .ok m ∧ ∃ c, counted b = .ok c ∧ Valid m c := by
  simp only [checkFile,bind_ok,validate_exact]

end WasmLink
