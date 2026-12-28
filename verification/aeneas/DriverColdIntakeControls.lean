import DriverColdIntakeRun
import DriverDriveSetupControls
import DriverLivePopulationControls

/-! Local nonvacuity at both translated cuts. The concrete shared files
are the live-population witness, including its placeholder parser tables.
No worker or cross-crate parser success is inferred from these controls. -/
namespace LinkReference.Equivalence.DriverColdIntake.Controls
open Aeneas Aeneas.Std Result
open DriverProductionRoot DriverProductionObserve DriverDriveSites
open DriverFreshExits (argv)
open DriverPositiveExample
open DriverDriveSetup.Controls (output priorDisk)
open DriverDriveSetup (advice)
open DriverPrepareLoaded (Frame)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] callFull callExpanded DriverDriveSetup.prepopulate

local instance : bald_input_materialize.Foreign Unit :=
  { SharedTypes.units Unit with type0 := Unit, type1 := Unit, type2 := Unit }
local instance : bald_input_materialize.Calls Unit := ⟨fun _ => ok (),fun _ _ _ _ => fail .undef⟩

def frame : Frame Nat := ⟨1,2,7,4,0,5,6,8,false,.Executable⟩

def pair (a b : BaldStage.Parsed Unit) : Operands Unit Unit Nat Unit where
  frame := frame
  slot := fun h => if h.isSome then 1 else 0
  worker := fun _ => bald_par.Par.alone
  arena := fun _ => ()
  estimate := some 1296
  names := ⟨[],[],by scalar_tac⟩
  reports := {entry := some "_start"}
  positions := fun _ => [6,7]
  objectBytes := fun _ => 1296
  scripts := fun _ => []
  units := fun _ => [⟨"a.o",PC.first,a⟩,⟨"b.o",LinkShared.second,b⟩]

def fallback : Aux String Unit :=
  ⟨fun _ _ => .error "old",fun _ => .error "script",fun _ => .error "member",
    fun _ => true,fun _ => "context"⟩

private theorem exampleFiles (wide : System.Platform.numBits = 64) (debug : Bool)
    {a b : _root_.DriverLoadedObjects.File Unit}
    (left : DriverLivePopulation.buffer (_root_.DriverLoadedObjects.files Unit) a = PC.first)
    (right : DriverLivePopulation.buffer (_root_.DriverLoadedObjects.files Unit) b = LinkShared.second)
    (first : a.origin.archive_name_len.val = 0)
    (second : b.origin.archive_name_len.val = 0) (x86 : a.e_machine.val = 62) :
    ∃ u w : BaldStage.Parsed Unit,
      BaldStage.bytesOf u.file.data = PC.first ∧ BaldStage.bytesOf w.file.data = LinkShared.second ∧
      (setup (pair u w) debug output fallback).setup PC.files argv = .ok () ∧
      DriverDriveMember.call (ε := String) (pair u w).units () = some (.ok (),()) ∧
      Transfer (pair u w).worker (pair u w).arena frame (pair u w).names (pair u w).reports
        [u,w] (some [9]) ⟨[u,w],[0,1],[],[],none,[],none,[],none,[],none⟩ := by
  let u : BaldStage.Parsed Unit := ⟨a,fun _ => []⟩
  let w : BaldStage.Parsed Unit := ⟨b,fun _ => []⟩
  have dirs : DriverLivePopulation.Direct (parsed Unit) [u,w] := by
    intro x mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl first
    · exact .inl second
  refine ⟨u,w,left,right,DriverDriveSetup.callerReady output 7 debug (some 1296) fallback,
    (DriverDriveMember.returned fallback (pair u w).units (g := ())
      (first := ⟨"a.o",PC.first,u⟩) (rest := [⟨"b.o",LinkShared.second,w⟩]) rfl x86).1,?_⟩
  exact transfer (pair u w).worker (pair u w).arena frame (pair u w).names
    (pair u w).reports [u,w] wide rfl rfl (by constructor <;> rfl) dirs (by scalar_tac) _

theorem witness (wide : System.Platform.numBits = 64) (debug : Bool) :
    ∃ u w : BaldStage.Parsed Unit,
      BaldStage.bytesOf u.file.data = PC.first ∧ BaldStage.bytesOf w.file.data = LinkShared.second ∧
      (setup (pair u w) debug output fallback).setup PC.files argv = .ok () ∧
      DriverDriveMember.call (ε := String) (pair u w).units () = some (.ok (),()) ∧
      Transfer (pair u w).worker (pair u w).arena frame (pair u w).names (pair u w).reports
        [u,w] (some [9]) ⟨[u,w],[0,1],[],[],none,[],none,[],none,[],none⟩ :=
  exampleFiles wide debug DriverLivePopulation.Controls.witness.2.2.1
    DriverLivePopulation.Controls.witness.2.2.2.1 rfl rfl rfl

/-- Install the witnessed batch as the expansion leaf. All three old
Aux calls fail, and the old context changes errors. The projected
caller still passes the exact two files and IDs to any finish. -/
theorem runWitness {i : BaldStage.Inner} {R D L : Type}
    (r : Sites i Unit String Unit R D L) (wide : System.Platform.numBits = 64)
    (debug : Bool) :
    let r₀ := {r with expand := fun _ _ => .ok ()}
    ∃ u w : BaldStage.Parsed Unit,
      BaldStage.bytesOf u.file.data = PC.first ∧ BaldStage.bytesOf w.file.data = LinkShared.second ∧
      (caller (pair u w) r₀ debug output fallback id id "unsupported").run PC.files argv =
        r.finish ⟨[u,w],[0,1],[],[],none,[],none,[],none,[],none⟩ := by
  intro r₀
  obtain ⟨u,w,left,right,ready,member,t⟩ := witness wide debug
  let o := pair u w
  let s := setup o debug output fallback
  let v := view o r₀ debug
  let l := live o r₀ "unsupported"
  let j := aux o r₀ debug output fallback id id
  have both : ∀ g, l.expand PC.files argv = .ok g →
      j.implicitArgs g = .ok () ∧ j.member g = .ok g := by
    rintro ⟨⟩ _
    refine ⟨DriverDriveImplicit.implicitArgs (DriverDriveMember.project s o.units)
      v () ⟨rfl,rfl,rfl⟩,?_⟩
    change (DriverDriveMember.project s (pair u w).units).member () = _
    simp only [DriverDriveMember.project,member]
  refine ⟨u,w,left,right,?_⟩
  change (project l j PC.files).run PC.files argv = _
  rw [DriverDriveSites.run l j PC.files ready both]
  change (project l j PC.files).expanded () = _
  have step : (project l j PC.files).expanded () = (l.load ()).bind l.finish :=
    DriverDriveRefusal.expandedSite
      (DriverDriveImplicit.install (DriverDriveMember.project s o.units) v)
      PC.files id id l (DriverDriveRefusal.ordinary scope) ()
  rw [step]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pop,_⟩ := t
  unfold DriverLivePopulation.calls at pop
  have hit : l.load () = .ok ⟨[u,w],[0,1],[],[],none,[],none,[],none,[],none⟩ := by
    simp only [l,live,DriverLivePopulation.sites,DriverLoadedObjects.sites,eagerSites]
    have okLoad : DriverEagerPopulation.prepareLoaded
        (_root_.DriverLoadedObjects.production (parsed Unit) (o.worker o.frame.par)
          (o.arena o.frame.input_context) .Executable
          (DriverLivePopulation.quiet (parsed Unit) (o.worker o.frame.par)
            (o.arena o.frame.input_context) o.names o.reports)) ((o.units ()).map Raw.object) =
        some ⟨[u,w],[0,1],[],[],none,[],none,[],none,[],none⟩ := pop
    erw [okLoad]
    rfl
  rw [hit]
  rfl

/-- Same setup and continuation with an existing output. Fail precisely
at startStripped, before expansion, even with a different old error. -/
theorem rejectExisting {i : BaldStage.Inner} {R D L : Type}
    (r : Sites i Unit String Unit R D L) (a b : BaldStage.Parsed Unit) (debug : Bool) :
    let o := pair a b
    let j := DriverIntakeJoin.aux (setup o debug output fallback) (view o r debug)
      priorDisk id id
    let l := live o r "unsupported"
    callFull (leaves l j priorDisk argv) = some (.returned (.error "staging")) ∧
    (project l j priorDisk).run priorDisk argv = .error "staging" := by
  intro o j l
  have size : (priorDisk.read "out").map ByteArray.size = some advice := by
    change some (Array.replicate advice (0 : UInt8)).size = some advice
    rw [Array.size_replicate]
  have bad : (leaves l j priorDisk argv).setup = .error "staging" := by
    change (DriverDriveSetup.install output 7 debug (some 1296) fallback).setup priorDisk argv = _
    simp only [DriverDriveSetup.install,ite_true,size,
      DriverDriveSetup.existing output 7 debug (some 1296) "staging" rfl]
    rfl
  have ret : callFull (leaves l j priorDisk argv) = some (.returned (.error "staging")) := by
    rw [fullResult,bad]
  refine ⟨ret,?_⟩
  change linkFull (leaves l j priorDisk argv) = _
  apply Option.some.inj
  unfold linkFull
  rw [Option.some_get,ret]
  rfl

#print axioms witness
#print axioms runWitness
#print axioms rejectExisting
end LinkReference.Equivalence.DriverColdIntake.Controls
