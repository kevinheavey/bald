import DriverFinishId
import DriverBuildIdPairExample

/-! Exercise the finish proof with the PC32 replay's stores. Change only
the ID option, then only the file backing of its section. -/
namespace DriverFinishId.Controls
open LinkReference LinkReference.Equivalence DriverGnuDomain DriverPositiveExample.PC
open DriverIdentifyCall DriverNoBuildId DriverNoIdAtFinish
open DriverRouteEvidence.Witness (args j1 job_)
open DriverStaticOpenFinish DriverStaticOpenFinish.Example
open DriverFinishTrace.Example (base bytes fixed)
open DriverWitness (programOf)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The two settings returned by the replay's loader. -/
noncomputable def config (r : JoinWitness.Run) : LinkFinish.Options :=
  { j1.finish with buildId := r.p.options.buildId.map fun n => .bytes (bytes r n) }

noncomputable def driver := install base (payload (widths config) bytes)

private theorem earlier {fs argv p extra kept x t l}
    (r : Ready (driven driver) meaning fs argv p extra kept x t l) :
    Ready (driven (disabled calls)) meaning fs argv p extra kept x t l :=
  ⟨r.chose,r.scanned,r.enough,r.placed⟩

private theorem fields : StaticWrite driver meaning where
  extent _ _ _ _ _ _ _ _ _ r := staticWrite.extent _ _ _ _ _ _ _ _ _ (earlier r)
  headers _ _ _ _ _ _ _ _ _ _ _ r := staticWrite.headers _ _ _ _ _ _ _ _ _ _ _ (earlier r)

private theorem stages : OutputOwes driver meaning := by
  intro stage sel slots _ _ _ _ _ _ _ _ _ _ r
  exact owes stage sel slots _ _ _ _ _ _ _ _ _ _ (earlier r)

theorem pc32 (place : Nat → Fixed) (hash : ByteArray → Nat) :
    let info := metadata (widths config run) fate.table place
    (config run).strip = .all ∧ info = none ∧
    decision (some hash) info file = .whole (some (file.size.toUInt64,hash file)) ∧
    LinkRoutes.Stage.extent base (programOf run) () () = some file.size ∧
    file.size.toUInt64.toNat = file.size ∧
    LinkRoutes.Stage.link driver files args = some file ∧ Shows program file ∧
    Relr.Elf.number file 4099 4 = 1 ∧ ¬ Excused program := by
  have chosen : (driven driver).select files args = some (programOf run) := by
    unfold driven LinkRoutes.Stage.inputs
    dsimp only [driver,install,base]
    rw [DriverBuildIdPair.Example.loaded]
    rfl
  have opened : base.openInputs files args = some (run,()) := by
    dsimp only [base]
    rw [DriverBuildIdPair.Example.loaded]; rfl
  have cfg : config run = (DriverStripParity.state true ["a.o","b.o"]).job.finish := by
    rw [show (DriverStripParity.state true ["a.o","b.o"]).job = j1 from job_]
    unfold config
    rw [show run.p.options.buildId = none from DriverBuildIdPair.Example.widthOff]
    rfl
  have r : Ready (driven driver) meaning files args program [] (fun _ => true)
      (programOf run) run ((),()) := ⟨ready.chose,ready.scanned,ready.enough,ready.placed⟩
  obtain ⟨absent,extent,size,_,result,_,right⟩ := DriverFinishId.link base config bytes
    (strip := true) (paths := ["a.o","b.o"]) rfl fields stages pc opened cfg chosen r
    (DriverStaticOpenFinish.Example.written run ((),())) fate.table place
  refine ⟨rfl,absent,?_,extent,size,result,right,replay.2.2.2⟩
  exact congrArg (fun info => decision (some hash) info file) absent

private def note (nobits : Bool) : Fixed := ⟨nobits,⟨3,5,⟨#[1]⟩⟩⟩

theorem changed :
    let live := metadata (widths config fixed) none (fun _ => note false)
    let empty := metadata (widths config fixed) none (fun _ => note true)
    decision (α := Unit) none live file = .descriptor 24 ⟨#[1]⟩ ∧
    writer live ByteArray.empty = none ∧
    driver.identify fixed file = none ∧
    empty = some (note true) ∧ decision (α := Unit) none empty file = .whole none ∧
    writer empty file = some file := by
  exact ⟨rfl,rfl,requested,rfl,rfl,rfl⟩

#print axioms pc32
#print axioms changed
end
end DriverFinishId.Controls
