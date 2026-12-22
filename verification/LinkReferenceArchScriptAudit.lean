import LinkReferenceArchAudit
import LinkReferenceArchScript

/-! Run a placement script on the instruction sizes and program headers
of an existing image. -/
namespace LinkReference.Arch.Script
open LinkObjects Relr.Elf

def Target.image (b : ByteArray) (stripped : Bool) : Target where
  headers := some (Packing.ScriptLayout.tableSize b)
  observe p := do return (← Infer.discover p b stripped).1.job

end LinkReference.Arch.Script
