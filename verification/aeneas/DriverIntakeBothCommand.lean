import DriverColdIntakeRun
import DriverStripParity
import BaldStageNames

/-! Raw GNU words and their projection at the driver boundary. In this
two-command family the common flags are disjoint. The reference parser
determines the settings. Agreement of the Bald command reader with
that projection remains an explicit front-end obligation. -/
namespace LinkReference.Equivalence.DriverIntakeBoth
open DriverProductionObserve (paths)
open DriverPositiveExample DriverGnuDomain DriverStripParity
open DriverColdIntake (cold)
open DriverFreshExits (incremental request)
open CoreLink (Snapshot)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def words (strip : Bool) := argv strip paths
def command (strip : Bool) := (state strip paths).job

def settings (strip : Bool) : BaldStage.Settings :=
  let j := command strip
  { entry := j.options.start.bytes, forced := j.options.forced.map (·.bytes)
    defined := j.options.definitions.map fun d => (d.name.bytes,d.value)
    gc := j.gc, index := j.frameHeader, finish := j.finish, words := words strip }

/-- CommonArgs projections only on these two words lists. The GNU -s
arm in bald-args-plain sets strip_all, while -S selects strip_debug. -/
def stripAll (x : BaldStage.Settings) := x.finish.strip == .all
def stripDebug (x : BaldStage.Settings) := x.finish.strip == .debug

theorem reference (b : Bool) :
    Domain PC.files (words b) ∧
    inv.select (words b) = .ok (⟨.bfd,false⟩,words b) ∧
    (inv.expand (words b) : Snapshot _) = pure (words b) ∧
    job b paths = pure (command b) ∧
    (command b).inputs = paths.map item ∧ (command b).output = "out" ∧
    (command b).kind = .executable ∧ (command b).loading.executableStack = false ∧
    BaldStage.SameOptions (settings b) (command b) ∧ (settings b).words = words b := by
  have dom : Domain PC.files (argv true paths) := pc
  obtain ⟨sel,exp,_,_,inputs,_,kind,_,output,stack⟩ := DriverStripParity.intake dom b
  exact ⟨toggle dom b,sel,exp,exactJob dom b,inputs,output,kind,stack,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem flags (b : Bool) :
    (settings b).finish.strip = (if b then .all else .nothing) ∧
    stripAll (settings b) = b ∧ stripDebug (settings b) = false ∧
    (words b).contains "-s" = stripAll (settings b) ∧
    (words b).contains "-S" = stripDebug (settings b) ∧
    (settings b).gc = false ∧ (settings b).finish.icf = none ∧
    (settings b).finish.relocatable = false ∧ (settings b).forced = [] := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The supplied cold state disables default eligibility. Without
this restriction the unstripped command needs the actual debug probe. -/
theorem fresh (b : Bool) :
    DriverFreshExits.Fresh PC.files cold ∧ request (words b) = none ∧
    incremental (command b) (request (words b)) cold.eligible = false ∧
    (∀ p, DriverFreshExits.repair (DriverFreshExits.loaded PC.files cold)
      (incremental (command b) (request (words b)) cold.eligible) (cold.probes p) = none) := by
  refine ⟨(DriverProductionObserve.fresh DriverColdIntake.scope cold rfl).1,?_⟩
  cases b <;> exact ⟨rfl,rfl,fun _ => rfl⟩

theorem distinguish :
    words true = DriverFreshExits.argv ∧
    words false = ["-static","-z","noexecstack","-o","out","a.o","b.o"] ∧
    words false ≠ words true ∧ (settings false).finish.strip ≠ (settings true).finish.strip ∧
    incremental (command false) (request (words false)) true = true ∧
    incremental (command true) (request (words true)) true = false := by
  refine ⟨rfl,rfl,by decide,?_,rfl,rfl⟩
  change LinkFinish.Strip.nothing ≠ .all
  intro h
  cases h

#print axioms reference
#print axioms flags
#print axioms fresh
#print axioms distinguish
end LinkReference.Equivalence.DriverIntakeBoth
