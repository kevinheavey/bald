import DriverNoIdAtFinish
import DriverFinishWitness

namespace DriverNoIdAtFinish.Examples
open LinkReference LinkReference.Equivalence SystemLink.Stages
open DriverIdentifyCall DriverNoBuildId DriverFinish.Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def lengths : Nat → Nat
  | 1 => 18
  | 2 => 5
  | 3 => 9
  | _ => 0

/-- The surviving arm really occurs on the stripped executable. -/
theorem emitted : Emitted own 4 ⟨false,hex⟩ := by
  refine ⟨rfl,rfl,by decide,rfl,lengths,1,?_⟩
  -- Check the directory fields and note together so the kernel can reuse reads of own.
  have mk := @DriverNotePrepared.Directory.mk own lengths
  simp only [← and_imp] at mk
  apply And.imp_left mk
  decide +kernel

theorem survives :
    let info := metadata {buildId := some 4} none (fun _ => ⟨false,hex⟩)
    request info ≠ none ∧ ∃ out, call (some hex.payload) own = some out ∧
      LinkFinish.Extends own out ∧ out ≠ own := by
  intro info
  have h : DriverFinish.Prepared own (request info) := emitted.prepared
  obtain ⟨out,run,ext,diff⟩ := changed
  exact ⟨(by intro e; cases e),out,(agrees h).trans ((writer_eq ..).trans run),ext,diff⟩

/-- NOBITS suppresses the call but cannot be treated as absent metadata.
A zero-width backed note also cannot take the disabled branch. -/
theorem controls :
    let info := metadata {buildId := some 4} none (fun _ => ⟨true,hex⟩)
    info ≠ none ∧ request info = none ∧
    request (metadata {buildId := some 0} none (fun _ => ⟨false,⟨0,0,.empty⟩⟩)) ≠ none ∧
    ¬ Emitted own 4 ⟨true,hex⟩ ∧ ¬ Emitted own 5 ⟨false,hex⟩ ∧
    call (some hex.payload) .empty = none := by
  exact ⟨(by intro e; cases e),rfl,(by intro e; cases e),
    fun h => Bool.noConfusion h.backed,fun h => (by decide +kernel : hex.payload.size ≠ 5) h.width,
    by decide +kernel⟩

private def parsedWidth (flags : List String) : Option (Option Nat) := do
  let disk : CoreLink.Files := {read := fun _ => none}
  let state ← ((Invocation.driver "ld.bfd").interpret
    ("-static" :: flags ++ ["a.o"]) : CoreLink.Snapshot _).run disk |>.toOption
  return state.job.finish.buildId.map (·.size)

theorem order :
    parsedWidth ["--build-id=0xdeadbeef","--no-build-id"] = some none ∧
    parsedWidth ["--no-build-id","--build-id=0xdeadbeef"] = some (some 4) := by
  decide +kernel

open SystemLink.Scripted in
private def discard : Source :=
  {statements := [.output {name := "/DISCARD/",items := [.select (Relr.Dynamic.Script.exactName ".note.gnu.build-id")]}]}

attribute [local cbv_eval] Std.HashMap.contains_insert Std.HashMap.contains_emptyWithCapacity

theorem removed (place : Nat → Fixed) :
    let t := SystemLink.Scripted.tableOf discard #[] [SystemLink.propertyName,".note.gnu.build-id",".eh_frame_hdr"]
    metadata {buildId := some 4} (some t) place = none := by
  intro t
  apply (absent ..).mpr
  right
  unfold t discarded SystemLink.Scripted.tableOf
  decide_cbv

#print axioms emitted
#print axioms survives
#print axioms controls
#print axioms order
#print axioms removed
end DriverNoIdAtFinish.Examples
