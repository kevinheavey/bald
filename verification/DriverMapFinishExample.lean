import DriverMapFinish
import DriverBuildIdPairExample
import DriverLatePairReplay
import DriverFramesPairExample
import DriverStripPair

/-! The GNU PC32 fixture supplies layout and the image for the stores.
Compare its original Calls, the parsed identify model and the independent
reference finish on the stripped command. This is a model replay, not
execution evidence for the Rust driver. -/
namespace DriverMapFinish.Example
open LinkReference LinkReference.Equivalence DriverPositiveExample.PC
open DriverGnuDomain
open DriverRouteEvidence.Witness (args)
open DriverStaticOpenFinish DriverStaticOpenFinish.Example
open DriverFinishTrace.Example (actual base options bytes fixed)
open DriverWitness (programOf)
open SystemLink.Meaning (Means)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem earlier {fs argv p extra kept x t l}
    (r : Ready (driven actual) meaning fs argv p extra kept x t l) :
    Ready (driven (disabled calls)) meaning fs argv p extra kept x t l :=
  ⟨r.chose,r.scanned,r.enough,r.placed⟩

private theorem fields : StaticWrite actual meaning where
  extent _ _ _ _ _ _ _ _ _ r := staticWrite.extent _ _ _ _ _ _ _ _ _ (earlier r)
  headers _ _ _ _ _ _ _ _ _ _ _ r := staticWrite.headers _ _ _ _ _ _ _ _ _ _ _ (earlier r)

private theorem stages : OutputOwes actual meaning := by
  intro stage _ _ _ _ _ _ _ _ _ _ _ _ r
  by_cases h : stage = .unwinding
  · subst stage
    exact DriverFramesPair.Example.replayOwes _ _ _ _ _ _ _ _ _ _ (earlier r)
  exact DriverLatePair.owes stage _ _ _ _ _ _ _ _ _ _ (earlier r)

private theorem chosen : (driven actual).select files args = some (programOf run) := by
  unfold driven LinkRoutes.Stage.inputs
  dsimp only [actual,DriverIdentifyCall.install,base]
  rw [DriverBuildIdPair.Example.loaded]
  rfl

/-- The old fixture's identify checks its input against the image. It is
only evaluated on the actual write, never replaced by a global identity. -/
theorem original : LinkRoutes.Stage.link calls files args = some file := by
  have select : (driven calls).select files args = some (programOf run) := rfl
  have made : (driven calls).write (programOf run) run ((),()) = some file := written run ((),())
  rw [DriverFinishTrace.lastCall select ready.scanned ready.placed made]
  exact ite_eq_left rfl

/-- The settings-dependent replay returns the exact original byte array.
The reference actually runs the parsed finish stage on the same write. -/
theorem replay :
    Domain files args ∧ ¬ Excused program ∧
    (driven actual).finish (programOf run) ((),()) file = some file ∧
    LinkRoutes.Stage.link actual files args = LinkRoutes.Stage.link calls files args ∧
    LinkRoutes.Stage.link calls files args = LinkRoutes.Stage.link (disabled calls) files args ∧
    LinkRoutes.Stage.link actual files args = LinkRoutes.Stage.link (disabled actual) files args ∧
    LinkRoutes.Stage.link actual files args = referenceFor inv files args ∧
    LinkRoutes.Stage.link actual files args = some file ∧ Means program file ∧ Shows program file ∧
    (∃ s : Command.State, (inv.interpret args : CoreLink.Snapshot _).run files = .ok s ∧
      s.job.finish.buildId = none ∧ ∃ y,
      (SystemLink.Finish.stage s.job.finish image).run Command.fixedBytes file = .ok y ∧
      LinkRoutes.Stage.link actual files args = some y.file) ∧
    Relr.Elf.number file 16 2 = 2 ∧ Relr.Elf.number file 18 2 = 62 ∧
    Relr.Elf.number file 4099 4 = 1 := by
  have r : Ready (driven actual) meaning files args program [] (fun _ => true)
      (programOf run) run ((),()) := ⟨ready.chose,ready.scanned,ready.enough,ready.placed⟩
  have made : (driven actual).write (programOf run) run ((),()) = some file := written run ((),())
  obtain ⟨finish,result,equal,means,right⟩ := DriverMapFinish.link options bytes
    (fun _ => rfl) rfl fields stages pc rfl chosen r made
  have ref : referenceFor inv files args = some file :=
    (DriverStripPair.links .stripped).trans (congrArg some file_is.symm)
  obtain ⟨s,parsed,_,_,off⟩ := DriverBuildIdPair.interpreted pc
  have parse : (inv.interpret args : CoreLink.Snapshot _).run files =
      .ok (DriverStripPair.parsed .stripped) := by
    rw [show args = DriverStripPair.raw .stripped from rfl,DriverStripPair.interpret]
    rfl
  cases Except.ok.inj (parsed.symm.trans parse)
  obtain ⟨y,ran,out⟩ := DriverStripPair.finished .all
  rw [← file_is] at ran out
  have old := DriverStaticOpenFinish.link staticWrite (fun stage _ _ => DriverLatePair.owes stage)
    rfl ready (written run ((),()))
  refine ⟨pc,bfd.2.2,finish,result.trans original.symm,original.trans old.1.symm,equal,
    result.trans ref.symm,
    result,means,right,⟨_,parse,off,y,ran,result.trans (congrArg some out.symm)⟩,?_,?_,?_⟩
  · decide_cbv
  · decide_cbv
  · rw [file_is]
    exact DriverFramesPair.Example.pair.2.2.1

/-- Substituting the disabled call globally would mask this failure on
the same write. Only the request for a one-byte ID has been added. -/
theorem requestedFails :
    let argv := "--build-id=0x01" :: args
    LinkRoutes.Stage.link actual files argv = none ∧
    LinkRoutes.Stage.link (disabled actual) files argv = some file := by
  intro argv
  obtain ⟨select,made,_,failed⟩ := DriverFinishTrace.Example.missing
  have sel : (driven (disabled actual)).select files argv = some (programOf fixed) := select
  exact ⟨failed,(DriverFinishTrace.lastCall sel rfl rfl made).trans rfl⟩

#print axioms original
#print axioms replay
#print axioms requestedFails
end
end DriverMapFinish.Example
