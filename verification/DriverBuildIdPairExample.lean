import DriverBuildIdPair
import DriverFinishTraceExample
import DriverGnuDomainPositive

/-! Exercise the static PC32 fixture with its settings-dependent identify
call, including a second command which needs a descriptor in the same file.
The fixture supplies the image and addresses, not a production layout. -/
namespace DriverBuildIdPair.Example
open LinkReference LinkReference.Equivalence SystemLink.Stages
open DriverGnuDomain DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args j1 job_ o1)
open DriverStaticOpenFinish.Example
open DriverFinishTrace.Example (actual load fixed options base bytes)
open DriverIdentifyCall DriverNoBuildId
open DriverWitness (programOf)
open LinkEvaluate (go_is)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem loaded : load files args = some run := by
  obtain ⟨_,parsed,_,_,off⟩ := interpreted pc
  unfold load
  rw [parsed]
  simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some,off]

theorem widthOff : (options run).buildId = none :=
  selected pc bfd.1 []

private theorem sameJob {j} (h : HandsFor inv files args j) : j = j1 := by
  obtain ⟨_,_,one,_,_,_,_⟩ := h
  exact (congrArg Command.State.job
    (Except.ok.inj (one.symm.trans DriverFinishTrace.Example.parsed))).trans job_

private theorem parser : Settings.ClaimFor inv
    (fun fs argv => (load fs argv).map options) meaning.on where
  sound := by
    rintro _ _ o f s ⟨rfl,rfl⟩ ⟨j,_,_,_,hands,opened,informed,rfl,_⟩ ran
    have eq := sameJob hands
    subst j
    cases opened.symm.trans ((go_is _ _).symm.trans opens)
    cases informed.symm.trans informs
    rw [loaded] at ran
    cases ran
    exact ⟨by kernel_rfl,List.all_eq_true.mp
      (show ((options run).conditions o1 j1.finish).all Prod.snd = true by kernel_rfl)⟩
  complete := by
    rintro _ _ _ _ ⟨rfl,rfl⟩
    rw [loaded]; rfl

/-- This also discharges the interface for every Ready write in the
fixture. Even the choice of table and placement may vary with layout. -/
theorem inputs (table : Unit × Unit → Option SystemLink.Scripted.Table)
    (place : JoinWitness.Run → Unit × Unit → Nat → Fixed) :
    FinishInputs (fun s l _ => request (metadata (options s) (table l) (place s l)))
      actual meaning := by
  intro fs argv _ _ _ x _ l b r _
  obtain ⟨rfl,rfl⟩ := r.chose.linked.1
  obtain rfl := r.chose.knows.1
  obtain ⟨absent,_,last⟩ := DriverBuildIdPair.finish base options bytes
    (m := meaning) rfl parser pc ⟨rfl,rfl⟩ (by rw [loaded]; rfl) r.chose
    l b (table l) (place (programOf run).settings l)
  dsimp only
  rw [absent]
  exact ⟨last,True.intro⟩

private theorem selects {argv r} (h : load files argv = some r) :
    (driven actual).select files argv = some (programOf r) := by
  unfold driven LinkRoutes.Stage.inputs
  dsimp only [actual,install,base]
  rw [h]
  rfl

/-- The metadata, byte stores, last call and observed return all refer to
the same unexcused executable. The displacement at .text + 3 survives. -/
theorem replay (place : Nat → Fixed) :
    let info := metadata (options run) fate.table place
    fate.options.buildId = none ∧ info = none ∧ writer info file = some file ∧
    Unchanged info file ∧ (driven actual).write (programOf run) run ((),()) = some file ∧
    (driven actual).finish (programOf run) ((),()) file = some file ∧
    LinkRoutes.Stage.link actual files args = some file ∧ Shows program file ∧
    ¬ Excused program ∧ Relr.Elf.number file 16 2 = 2 ∧ Relr.Elf.number file 4099 4 = 1 := by
  have hands : HandsFor inv files args j1 := by
    obtain ⟨h,_,_,_,_⟩ := bfd.1
    rwa [sameJob h] at h
  obtain ⟨_,absent,noInfo,write,same⟩ := layoutFinish pc parser ⟨rfl,rfl⟩ hands
    (s := options run) (by rw [loaded]; rfl) ((go_is _ _).symm.trans opens)
    informs (by kernel_rfl) settles place file
  have r : Ready (driven actual) meaning files args program [] (fun _ => true)
      (programOf run) run ((),()) := ⟨ready.chose,ready.scanned,ready.enough,ready.placed⟩
  have made : (driven actual).write (programOf run) run ((),()) = some file := written run ((),())
  have id := (inputs (fun _ => fate.table) (fun _ _ => place) _ _ _ _ _ _ _ _ _ r made).1
    |>.trans same.2.2.1
  obtain ⟨_,right,kind,field,no⟩ := DriverStaticOpenFinish.Example.replay
  exact ⟨absent,noInfo,write,same,made,id,
    (DriverFinishTrace.lastCall (selects loaded) r.scanned r.placed made).trans id,
    right,no,kind,field⟩

/-- Reverse just the two options. Both executions reach the identical
write. Requesting one byte last fails on the missing descriptor. -/
theorem order :
    let off := "--build-id=0x01" :: "--no-build-id" :: args
    let on := "--no-build-id" :: "--build-id=0x01" :: args
    (driven actual).select files off = some (programOf run) ∧
    (driven actual).select files on = some (programOf fixed) ∧
    (driven actual).write (programOf run) run ((),()) = some file ∧
    (driven actual).write (programOf fixed) fixed ((),()) = some file ∧
    LinkRoutes.Stage.link actual files off = some file ∧
    LinkRoutes.Stage.link actual files on = none := by
  intro off on
  have a := selects (show load files ("--build-id=0x01" :: "--no-build-id" :: args) = some run by kernel_rfl)
  have b := selects (show load files ("--no-build-id" :: "--build-id=0x01" :: args) = some fixed by kernel_rfl)
  have x : (driven actual).write (programOf run) run ((),()) = some file := written run ((),())
  have y : (driven actual).write (programOf fixed) fixed ((),()) = some file :=
    DriverWitness.writes (programOf fixed) fixed ((),())
  have unchanged : actual.identify run file = some file := by
    change call ((options run).buildId.map (bytes run)) file = _
    rw [widthOff]; rfl
  exact ⟨a,b,x,y,(DriverFinishTrace.lastCall a rfl rfl x).trans unchanged,
    (DriverFinishTrace.lastCall b rfl rfl y).trans requested⟩

#print axioms inputs
#print axioms replay
#print axioms order
end
end DriverBuildIdPair.Example
