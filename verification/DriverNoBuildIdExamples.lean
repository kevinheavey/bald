import DriverNoBuildId
import DriverRouteEvidenceCommand

namespace DriverNoBuildId.Examples
open LinkReference LinkReference.Equivalence
open CoreLink (Snapshot)
open SystemLink.Stages (Settings)
open DriverIdentifyCall (Fixed request)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

open DriverRouteEvidence.Witness LinkShared.Run LinkEvaluate in
/-- Exercise the argument and layout premises on the two-object GNU link. -/
theorem ordinary (place : Nat → Fixed) (b : ByteArray) :
    let info := metadata {} fate.table place
    request info = none ∧ DriverIdentifyCall.call ((request info).map DriverFinish.Note.payload) b = some b ∧
      DriverFinish.identify (request info) b = some b ∧ LinkFinish.Extends b b := by
  have agree : Settings.Agrees {} o1 j1.finish := by
    exact List.all_eq_true.mp (show (({} : Settings).conditions o1 j1.finish).all Prod.snd = true by kernel_rfl)
  exact finish place b ((go_is _ _).symm.trans opens) informs agree settles (.inl (by kernel_rfl))

/-- The outer option distinguishes failure to parse from a suppressed ID.
Record the original width, the script decision, metadata presence and
request presence separately. No note bytes need to be read. -/
private def observe (args : List String) (script : Option String := none) (nobits := false) :
    Option (Option Nat × Bool × Bool × Bool) := do
  let disk : CoreLink.Files := {read := fun _ => none}
  let state ← ((Invocation.driver "ld.bfd").interpret ("-static" :: args ++ ["a.o"]) : Snapshot _).run disk |>.toOption
  let o ← (System.settings state.job .x86 script : Snapshot _).run disk |>.toOption
  guard (o.fixed && o.static && !o.lazy)
  let fate := SystemLink.Fate.make o ⟨{},#[]⟩
  let info := metadata {buildId := o.buildId} fate.table fun _ => ⟨nobits,⟨0,0,.empty⟩⟩
  return (o.buildId,discarded fate.table,info.isSome,(request info).isSome)

theorem negativeFlags :
    observe ["--build-id","--no-build-id"] = some (none,false,false,false) ∧
    observe ["--build-id=sha1","--build-id=none"] = some (none,false,false,false) := by
  constructor <;> kernel_rfl

#guard observe ["--build-id"] (some "SECTIONS { /DISCARD/ : { *(.note.gnu.build-id) } }") ==
  some (some 20,true,false,false)

open SystemLink.Scripted
private def source : Source :=
  {statements := [.output {name := "/DISCARD/",items := [.select (Relr.Dynamic.Script.exactName ".note.gnu.build-id")]}]}

attribute [local cbv_eval] Std.HashMap.contains_insert Std.HashMap.contains_emptyWithCapacity

/-- Check the parsed selector itself in the kernel, with the ID enabled. -/
theorem scriptDiscard (place : Nat → Fixed) (b : ByteArray) :
    let t := SystemLink.Scripted.tableOf source #[] [SystemLink.propertyName,".note.gnu.build-id",".eh_frame_hdr"]
    Unchanged (metadata {buildId := some 20} (some t) place) b := by
  intro t
  have gone : discarded (some t) = true := by unfold t discarded SystemLink.Scripted.tableOf; decide_cbv
  have off := (filtered {buildId := some 20} (some t) place).mpr (.inr (.inl gone))
  exact ⟨off,unchanged off b⟩

theorem sectionFilter :
    observe ["--build-id"] none true = some (some 20,false,true,false) ∧
    observe ["--no-build-id","--build-id"] = some (some 20,false,true,true) := by
  constructor <;> kernel_rfl

#print axioms ordinary
#print axioms negativeFlags
#print axioms scriptDiscard
#print axioms sectionFilter
end DriverNoBuildId.Examples
