import DriverLatePairReplay
import DriverOpenPair

/-! Completion of the fixed GNU PC32 replay. Its settings carry an already
computed image and layout. The driver writes that image with byte stores
and identification is disabled. This is a model result, with no claim
that production selection, placement or writing implements those calls. -/
namespace LinkReference.Equivalence.DriverFinishComplete
open SystemLink.Meaning
open DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args)
open DriverStaticOpenFinish (disabled)
open DriverStaticOpenFinish.Example (calls meaning run ready written staticWrite)
open DriverWitness (programOf)

noncomputable abbrev replay := driven (disabled calls)

/-- Placement precedes Ready. Neither slot sufficiency nor an exception
is needed for the replay's single layout. -/
theorem place {d argv p extra kept x t}
    (_ : Chose meaning d argv p extra kept x) (_ : replay.scan x = some t) :
    replay.place x t = some ((),()) := rfl

/-- Knowing the program fixes the settings used by the byte stores,
even for a different witness of growth, scanning or placement. -/
theorem write {d argv p extra kept x t l}
    (r : Ready replay meaning d argv p extra kept x t l) :
    replay.write x t l = some own := by
  obtain rfl := r.chose.knows.1
  exact (written t l).trans (congrArg some file_is)

theorem completes : Completes replay meaning where
  place _ _ _ _ _ _ _ chose scan := .inl (by rw [place chose scan]; rfl)
  write _ _ _ _ _ _ _ _ r := .inl (by rw [write r]; rfl)
  opens := DriverOpenStatic.opens staticWrite.extent staticWrite.headers
  finish := driver_finish (DriverIdentifyCall.disabled calls meaning)

/-- Recover the same readable, unchanged output and all late obligations
from Ready alone. In particular no successful write or open is assumed. -/
theorem total {d argv p extra kept x t l}
    (r : Ready replay meaning d argv p extra kept x t l) :
    replay.write x t l = some own ∧ replay.finish x l own = some own ∧
    LinkFinish.Extends own own ∧
    ∃ f, File.open own (meaning.places t l).startup = .ok f ∧ f.bytes = own ∧
      ∀ stage, Delivers stage ⟨p.grown extra,meaning.places t l,f⟩ := by
  have made := write r
  obtain ⟨f,read⟩ := completes.opens _ _ _ _ _ _ _ _ _ r made
  obtain ⟨out,done,frame⟩ := completes.finish _ _ _ _ _ _ _ _ _ r made
  have off : replay.finish x l own = some own := rfl
  rw [Option.some.inj (done.symm.trans off)] at frame
  have bytes := File.open_bytes read
  exact ⟨made,off,frame,f,read,bytes,fun stage =>
    DriverLatePair.owes stage _ _ _ _ _ _ _ _ _ f r made bytes read⟩

/-- The two actual object reads and the unexcused Ready witness use the
same snapshot. Check the displacement in the bytes returned by the reader. -/
theorem reached :
    DriverOpenPair.Batch files ∧ ¬ Excused program ∧
    replay.select files args = some (programOf run) ∧
    Ready replay meaning files args program [] (fun _ => true) (programOf run) run ((),()) ∧
    ∃ f, File.open own places.startup = .ok f ∧
      replay.write (programOf run) run ((),()) = some f.bytes ∧
      replay.finish (programOf run) ((),()) f.bytes = some f.bytes ∧
      Relr.Elf.number first 67 4 = 0 ∧ Relr.Elf.number f.bytes 4099 4 = 1 := by
  obtain ⟨made,off,_,f,read,bytes,_⟩ := total ready
  refine ⟨DriverOpenPair.positive,bfd.2.2,rfl,ready,f,read,?_⟩
  rw [bytes]
  obtain ⟨_,_,_,_,_,_,_,before,after,_⟩ := DriverLatePair.replay
  exact ⟨made,off,before,after⟩

#print axioms completes
#print axioms total
#print axioms reached
end LinkReference.Equivalence.DriverFinishComplete
