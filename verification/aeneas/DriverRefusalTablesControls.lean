import DriverRefusalTablesLookup

/-! Retarget the actual ELF64 .rela.text header to .data, leaving the
record intact. Reparse both directories and decode both sections. -/
namespace LinkReference.Equivalence.DriverRefusalTables
open DriverGnuDomain.MissingPair DriverRefusalRows LinkEvaluate
open Relr.Elf.Objects (readInfoAs)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def probe (b : ByteArray) :
    Option (Nat × Bool × List LinkCrel.Record × List LinkCrel.Record) := do
  let f ← (readInfoAs 8 1 b).toOption
  let sh ← f.sections[2]?
  let code ← f.sections[1]?
  let data ← f.sections[3]?
  return (sh.info, destinations 0 f, ← Edited.rowsFor b f code, ← Edited.rowsFor b f data)

theorem original : probe first = some (1,true,[referenceRow use],[]) := by kernel_rfl

/-- e_shoff + 2 * e_shentsize + offsetof(Elf64_Shdr, sh_info). -/
theorem retargeted : probe ⟨first.data.set! (248 + 2 * 64 + 44) 3⟩ =
    some (3,false,[],[referenceRow use]) := by kernel_rfl

#print axioms original
#print axioms retargeted
end LinkReference.Equivalence.DriverRefusalTables
