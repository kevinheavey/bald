import DriverLatePair
import DriverStaticOpenFinishExample

/-! The driver replay fixes the scan and layout from the PC32 example.
Its writer uses the driver stores. The obligations below use StaticLate
on that write, without appealing to the final conjunction of conditions. -/
namespace LinkReference.Equivalence.DriverLatePair
open SystemLink.Meaning DriverOwesJoin DriverPositiveExample.PC
open DriverStaticOpenFinish (disabled)
open DriverStaticOpenFinish.Example (calls meaning run ready written staticWrite)
open DriverRouteEvidence.Witness (args src)

theorem owes : ∀ stage, Owes (driven (disabled calls)) meaning stage := by
  apply StaticLate.owes
  intro _ _ p extra _ x t l b r made
  obtain ⟨rfl,grown,_⟩ := r.chose.knows
  have scan : run = t := Option.some.inj r.scanned
  have eq := Option.some.inj (made.symm.trans (written t l))
  subst t b
  change ∃ f, File.open file places.startup = .ok f ∧ StaticLate ⟨p.grown extra,places,f⟩ file
  rw [grown,file_is]
  exact ⟨opened,read,facts⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- The real command and a successful write inhabit the premises. Both
the reference and the replay return the same ET_EXEC with a live patch. -/
theorem replay :
    DriverGnuDomain.Domain files args ∧ ¬ Excused program ∧
    referenceFor (.driver "ld.bfd") files args = some own ∧
    LinkRoutes.Stage.link (disabled calls) files args = some own ∧ Shows program own ∧
    File.open own places.startup = .ok opened ∧ Five output ∧
    Relr.Elf.number first 67 4 = 0 ∧ Relr.Elf.number own 4099 4 = 1 ∧
    output.link.source.loads (output.strings 1) = true := by
  obtain ⟨result,right⟩ := DriverStaticOpenFinish.link staticWrite (fun stage _ _ => owes stage)
    rfl ready (written _ _)
  rw [file_is] at result right
  exact ⟨DriverGnuDomain.pc,bfd.2.2,bfd.2.1,result,right,read,five,
    by decide +kernel,by rw [← file_is]; decide_cbv,(libraries {}).2.2.2⟩

/-- One invented dependency fails the selection check on this output,
even though the original report's other fields are left unchanged. -/
theorem spurious (c : SystemLink.Stages.Chosen) (name : String) :
    ¬ DriverNoLibChoice.LibraryRow
      { DriverNoLibChoice.fromReader files src c with libraries := [name] } output.program := by
  rw [DriverNoLibChoice.row_iff,DriverNoLibChoice.exactLoads (p := output.program) (libraries c).1]
  simp

#print axioms owes
#print axioms replay
#print axioms spurious
end LinkReference.Equivalence.DriverLatePair
