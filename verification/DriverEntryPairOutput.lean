import DriverEntryPairExamples
import DriverStaticOpenFinishExample

/-! Identify the PC32 bytes independently checked in DriverEntryPairExamples
with both the GNU result and the output of the existing driver replay. -/
namespace DriverEntryPair
open LinkReference.Equivalence SystemLink.Meaning
open DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args)
open DriverStaticOpenFinish DriverStaticOpenFinish.Example
open DriverWitness (programOf)

theorem output :
    ∃ b, referenceFor (.driver "ld.bfd") files args = some b ∧
      (driven (disabled calls)).write (programOf run) run ((),()) = some b ∧
      File.open b places.startup = .ok opened ∧
      Relr.Elf.number b 24 8 = 0x401000 ∧
      (Case.mk (program.grown []) places opened).enters = true := by
  refine ⟨own,bfd.2.1,?_,startOpen,entryAgreement.2.2.2.1,?_⟩
  · exact (written run ((),())).trans (congrArg some file_is)
  · rw [case_is]
    exact entryAgreement.2.2.2.2.2

#print axioms output
end DriverEntryPair
