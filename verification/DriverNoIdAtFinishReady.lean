import DriverNoIdAtFinish
import DriverRouteEvidenceWitness
import DriverPositiveExample

namespace DriverNoIdAtFinish.Examples
open LinkReference LinkReference.Equivalence SystemLink.Stages
open DriverIdentifyCall DriverNoBuildId
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

open DriverRouteEvidence.Witness
open LinkShared.Run (files)
open DriverPositiveExample.Original (positive places)
open LinkEvaluate (go_is)

private theorem job {j} (h : Hands files args j) : j = j1 := by
  obtain ⟨_,_,one,_,_,_,_⟩ := h
  exact (congrArg Command.State.job (Except.ok.inj (one.symm.trans interprets))).trans job_

/-- Singleton parser contract checked against the actual two-object job. -/
private theorem parser : Settings.ClaimFor .gnu (fun _ _ => some {}) here where
  sound := by
    rintro _ _ o f s ⟨rfl,rfl⟩ ⟨j,_,_,_,hands,opened,informed,rfl,_⟩ ran
    cases ran
    have same := job hands
    subst j
    cases opened.symm.trans ((go_is _ _).symm.trans opens)
    cases informed.symm.trans informs
    exact List.all_eq_true.mp (show (({} : Settings).conditions o1 j1.finish).all Prod.snd = true by kernel_rfl)
  complete := by intros; rfl

private noncomputable def model :
    Meanings (LinkRoutes.Program types.types) types.Slots (types.Sections × types.Addresses) where
  on := here
  knows _ p kept := p = program.grown [] ∧ kept = fun _ => true
  slots _ := {}
  changes _ _ _ := false
  places _ _ := places

/-- An unexcused Ready write with every section kept. The route fixture
writes an empty byte array, deliberately unreadable as an ELF file. -/
theorem reached (table : Unit × Unit → Option SystemLink.Scripted.Table)
    (place : Unit → Unit × Unit → Nat → Fixed) (bytes : Unit → Nat → ByteArray) :
    let c := install stages (payload (fun _ => {}) bytes)
    let s := driven c
    FinishInputs (fun a l _ => request (metadata {} (table l) (place a l))) c model ∧
    ¬ Excused program ∧ ∃ x, s.select files args = some x ∧
      Ready s model files args program [] (fun _ => true) x () ((),()) ∧
      s.write x () ((),()) = some .empty ∧ s.finish x ((),()) .empty = some .empty ∧
      LinkFinish.Extends .empty .empty := by
  intro c s
  have inputs := noId stages model (fun _ => {}) place bytes parser
    (fun _ _ _ _ _ _ h => ⟨h.linked.1,rfl⟩) table (by
      rintro _ _ j ⟨rfl,rfl⟩ hands
      rw [job hands]; kernel_rfl)
  let x : LinkRoutes.Program types.types := ⟨(),[LinkShared.first,LinkShared.second],(),fun _ _ => true⟩
  have ready : Ready s model files args program [] (fun _ => true) x () ((),()) := by
    refine ⟨⟨⟨⟨rfl,rfl⟩,positive.1,?_⟩,rfl,rfl,rfl⟩,rfl,?_,rfl⟩
    · change (referenceFor .gnu files args).isSome = true
      rw [positive.2.1]; rfl
    · apply Slots.enough_of_lacking
      change Slots.lacking (program.grown []) {} (fun _ _ => false) (fun _ => true) = []
      kernel_rfl
  have written : s.write x () ((),()) = some ByteArray.empty := rfl
  obtain ⟨out,run,ext⟩ := driver_finish inputs _ _ _ _ _ _ _ _ _ ready written
  change some ByteArray.empty = some out at run
  cases run
  exact ⟨inputs,positive.2.2,x,rfl,ready,written,rfl,ext⟩

#print axioms reached
end DriverNoIdAtFinish.Examples
