import DriverPairHeaders
import DriverStaticOpenFinishExample

/-! Specialize the layout stage to the driver's PC32 store replay.
The replay supplies the already selected program and placed image. -/
namespace LinkReference.Equivalence.DriverPairHeaders
open SystemLink.Meaning DriverPositiveExample.PC
open DriverStaticOpenFinish (disabled)
open DriverStaticOpenFinish.Example (calls meaning run ready written)
open DriverRouteEvidence.Witness (args)

theorem owesLayout : Owes (driven (disabled calls)) meaning .layout := by
  intro _ _ p extra _ x t l b f r made _ read
  obtain ⟨rfl,grown,_⟩ := r.chose.knows
  have scan : run = t := Option.some.inj r.scanned
  have eq := Option.some.inj (made.symm.trans (written t l))
  rw [eq] at read
  subst t
  change File.open file places.startup = .ok f at read
  rw [file_is] at read
  have same := Except.ok.inj (read.symm.trans writtenLayout.2.1)
  subst f
  change Delivers .layout ⟨p.grown extra,places,opened⟩
  rw [grown]
  exact writtenLayout.2.2.2

/-- Exhibit every premise of Owes for the same call, bytes and file. -/
theorem replay :
    Ready (driven (disabled calls)) meaning files args program []
      (fun _ => true) (DriverWitness.programOf run) run ((),()) ∧
    (driven (disabled calls)).write (DriverWitness.programOf run) run ((),()) = some own ∧
    opened.bytes = own ∧ File.open own (meaning.places run ((),())).startup = .ok opened ∧
    Delivers .layout ⟨program.grown [],meaning.places run ((),()),opened⟩ := by
  have made := written run ((),())
  rw [file_is] at made
  have bytes : opened.bytes = own := file_is
  exact ⟨ready,made,bytes,opens_own,owesLayout _ _ _ _ _ _ _ _ _ _ ready made bytes opens_own⟩

#print axioms owesLayout
#print axioms replay
end LinkReference.Equivalence.DriverPairHeaders
