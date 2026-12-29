import DriverIntakeBothRun
import DriverColdIntakeControls

/-! Control the new branch, argv match and staging selection. The local
worker below supplies the two buffers from the live population witness
with placeholder tables. It deliberately rejects the other argv. -/
namespace LinkReference.Equivalence.DriverIntakeBoth.Controls
open Aeneas Aeneas.Std Result DriverDriveSites DriverProductionRoot
open DriverColdIntake (Operands Sites live parsed)
open DriverColdIntake.Controls (pair fallback witness)
open DriverDriveSetup.Controls (output priorDisk)
open DriverDriveSetup (advice)
open DriverPositiveExample

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] callFull prepare

def io : IOArgs String Unit Nat Nat :=
  ⟨output,fun stage path span workers tmpfs compares =>
    if stage == 8 && path == "out" && span == (advice,advice) &&
      workers == 4 && !tmpfs && compares then .error "ordinary" else .ok none,
    fun _ => true⟩

open Control_bald_output_split_map Control_bald_elf_driver

theorem rejectSplit :
    splitRows fn_writing (data_fn_writing.withRow 0
      [⟨"_3",.other "&(*_1).diagnostics.debug_names"⟩,
       ⟨"_2",.call "core::option::{core::option::Option<T>}::as_deref"
        [.move "_3" .other]⟩]) = false ∧
    morePre fn_pre (data_fn_pre.withRow 14
      [⟨"_39",.other "&_40"⟩,⟨"_36",.use (.bool true)⟩]) = false ∧
    moreParse fn_configure (data_fn_configure.withRow 7 [⟨"_4",.use (.bool true)⟩]) =
      false := by decide +kernel

theorem changedWord :
    (installAt io 7 (some 1296) fallback true).setup PC.files (words false) = .error "old" ∧
    (installAt io 7 (some 1296) fallback false).setup PC.files (words true) = .error "old" := by
  have ne := distinguish.2.2.1
  have raw (b : Bool) : (settings b).words = words b := rfl
  simp only [installAt,raw,ite_eq_right ne,ite_eq_right (Ne.symm ne)]
  exact ⟨rfl,rfl⟩

theorem stageErrors :
    (installAt io 7 (some 1296) fallback false).setup priorDisk (words false) =
      .error "ordinary" ∧
    (installAt io 7 (some 1296) fallback true).setup priorDisk (words true) =
      .error "staging" := by
  have size : (priorDisk.read "out").map ByteArray.size = some advice := by
    change some (Array.replicate advice (0 : UInt8)).size = some advice
    rw [Array.size_replicate]
  constructor
  · have failed := legacyError io 7 (some 1296) "ordinary" rfl
    have raw : (settings false).words = words false := rfl
    have outPath : (command false).output = "out" := rfl
    simp only [installAt,raw,ite_true,outPath,size,failed]
    rfl
  · rw [unchanged]
    have raw : words true = DriverFreshExits.argv := rfl
    simp only [DriverDriveSetup.install,raw,ite_true,size]
    rw [DriverDriveSetup.existing _ _ _ _ "staging" rfl]
    rfl

local instance : bald_input_materialize.Foreign Unit :=
  { SharedTypes.units Unit with type0 := Unit, type1 := Unit, type2 := Unit }
local instance : bald_input_materialize.Calls Unit := ⟨fun _ => ok (),fun _ _ _ _ => fail .undef⟩

def sample (u w : BaldStage.Parsed Unit) : Operands Unit Unit Nat Unit :=
  { pair u w with positions := fun _ => [0,1] }

variable {i : BaldStage.Inner} {R D L : Type} (r : Sites i Unit String Unit R D L)

def worker (b : Bool) : Sites i Unit String Unit R D L :=
  {r with settings := fun _ => settings b
          expand := fun _ (args : List String) => if args = words b then .ok () else .error "wrong argv"}

/-- Both calls use the same rows and arbitrary continuation. A
stripped-only expansion cannot supply the unstripped witness. -/
theorem both (wide : System.Platform.numBits = 64) :
    ∃ u w : BaldStage.Parsed Unit, BaldStage.bytesOf u.file.data = PC.first ∧
      BaldStage.bytesOf w.file.data = LinkShared.second ∧
      ∀ b, (caller (sample u w) (worker r b) b io fallback id id "unsupported").run
        PC.files (words b) = r.finish ⟨[u,w],[0,1],[],[],none,[],none,[],none,[],none⟩ := by
  obtain ⟨u,w,left,right,_,member,t⟩ := witness wide false
  refine ⟨u,w,left,right,?_⟩
  intro b
  have hit : (worker r b).expand PC.files (words b) = .ok () := by simp [worker]
  let o := sample u w
  have load : (live o (worker r b) "unsupported").load () =
      .ok ⟨[u,w],[0,1],[],[],none,[],none,[],none,[],none⟩ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pop,_⟩ := t
    unfold DriverLivePopulation.calls at pop
    have step : DriverEagerPopulation.prepareLoaded
        (_root_.DriverLoadedObjects.production (parsed Unit) (o.worker o.frame.par)
          (o.arena o.frame.input_context) .Executable
          (DriverLivePopulation.quiet (parsed Unit) (o.worker o.frame.par)
            (o.arena o.frame.input_context) o.names o.reports)) ((o.units ()).map Raw.object) =
        some ⟨[u,w],[0,1],[],[],none,[],none,[],none,[],none⟩ := pop
    simp only [live,DriverLivePopulation.sites,DriverLoadedObjects.sites,DriverProductionObserve.eagerSites]
    erw [step]
    rfl
  exact (handoff o (worker r b) b io fallback id id "unsupported" () hit rfl member _ load).2.2

theorem rejectWorker (u w : BaldStage.Parsed Unit) :
    let o := sample u w
    let r₀ := worker r true
    callFull (leaves (live o r₀ "unsupported") (aux o r₀ false io fallback id id)
      PC.files (words false)) = some (.dropped "wrong argv") := by
  intro o r₀
  apply workerError
  simp [r₀,worker,distinguish.2.2.1]

#print axioms rejectSplit
#print axioms changedWord
#print axioms stageErrors
#print axioms both
#print axioms rejectWorker
end LinkReference.Equivalence.DriverIntakeBoth.Controls
