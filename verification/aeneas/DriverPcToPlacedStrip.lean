import DriverStripPairSelection
import DriverStripParityControls
import DriverPcLastProfile
import DriverPcFinalBinRoute
import DriverPcRelroCommand

/-! Toggle only -s. Keep the parsed histories distinct, carry both
jobs to the same full selection, and evaluate the projected Rust
profile and bin tail on each original argument vector. This checks
the local option projections, without asserting Rust argv dispatch
or equality of the two final symbol tables. -/
namespace DriverPcToPlaced
open LinkReference LinkReference.Equivalence CoreLink LinkEvaluate
open DriverPositiveExample
open DriverRouteEvidence.Witness (args j1 src o1 job_)
open DriverStripParity DriverStripParity.Controls
open DriverGnuDomain (argv Domain inv)
open DriverPcFinalBin

def stripArgs (b : Bool) := argv b paths

def stripCommand (b : Bool) := (state b paths).job

theorem stripJob (b : Bool) :
    Domain PC.files (stripArgs b) ∧
    (inv.interpret (stripArgs b) : Snapshot _).run PC.files = .ok (state b paths) ∧
    (job b paths).run PC.files = .ok (stripCommand b) ∧
    (stripCommand b).finish.strip = (if b then .all else .nothing) ∧
    (stripCommand b).given = history b := by
  have member := toggle stripped b
  refine ⟨member,?_,?_,rfl,rfl⟩
  · rw [stripArgs,parsed member]; rfl
  · rw [exactJob member]; rfl

theorem stripProgram (b : Bool) :
    go (System.program (stripCommand b)) PC.files = .ok PC.program := by
  have equal := DriverStripPair.selection (xs := [("a.o",PC.flag 0),("b.o",PC.flag 1)])
    unstripped (prepared false) PC.named rfl staticPair.2.2.2
  rw [exactJob stripped,exactJob stripped] at equal
  have yes : go (System.program (stripCommand true)) PC.files = .ok PC.program := by
    rw [show stripCommand true = j1 from job_]
    exact PC.programs
  cases b
  · rw [go_is] at yes ⊢
    exact equal.symm.trans yes
  · exact yes

theorem stripRun (b : Bool) :
    (job b paths >>= System.program).run PC.files = .ok PC.program := by
  rw [exactJob stripped]
  exact (go_is _ _).symm.trans (stripProgram b)

theorem stripSettings (b : Bool) :
    go (stripCommand b).read PC.files = .ok (src,none) ∧
    go (System.settings (System.yielding (stripCommand b)) .x86 none) PC.files = .ok o1 ∧
    PC.program.options = o1 ∧ DriverPcRelro.Enabled PC.program := by
  have r : (stripCommand b).read (m := Snapshot) = j1.read := by
    rw [← job_]; cases b
    · exact (DriverStripParity.read paths).symm
    · rfl
  have s : System.settings (System.yielding (stripCommand b)) (m := Snapshot) =
      System.settings (System.yielding j1) := by
    rw [← job_]; cases b
    · exact (DriverStripParity.settings paths).symm
    · rfl
  rw [r,s]
  exact ⟨PC.sources,PC.setting,DriverPcRelro.command.2.2.2.2.1,DriverPcRelro.enabled⟩

theorem stripFlags (b : Bool) :
    (stripCommand b).options.flavor = some .gnu ∧ (stripCommand b).kind = .executable ∧
    (stripCommand b).options.script = none ∧ (stripCommand b).finish.buildId = none ∧
    (stripCommand b).finish.emitRelocs = false ∧ (stripCommand b).fixed = true ∧
    (stripCommand b).stacked = true ∧ (stripCommand b).loading.executableStack = false ∧
    (stripCommand b).output = "out" := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stripVersion (b : Bool) : linkerVersion (stripArgs b) = some false := by
  have e : preserveVersion (stripArgs b) = preserveVersion args := by
    funext v
    rw [untouched,preserveVersion,handleMiss]
    cases b <;> rfl
  rw [linkerVersion,e]
  exact version

open DriverPcLastProfile in
theorem stripProfile (b : Bool) :
    DriverPcLastProfile.profile (stripArgs b) PC.program.options.script.isSome =
      some (false,true,false,false,false) := by
    unfold profile
    rw [direct.2.2.1,groupMiss,orderMiss,start.1,start.2.1,start.2.2,copies,stripVersion]
    cases b <;> rfl

theorem stripTail (b on_ : Bool) :
    observe on_ (stripArgs b) = some (choices false false) ∧
    route on_ (stripArgs b) = some sources := by
  have same : observe on_ (stripArgs b) = observe on_ args := by
    unfold observe
    rw [stripVersion,version]
  rw [route,same]
  exact ⟨observations on_,routed on_⟩

theorem stripDistinct : stripArgs true ≠ stripArgs false ∧
    (stripCommand true).finish.strip ≠ (stripCommand false).finish.strip := by
  constructor
  · intro eq
    have wrong : "-s" = "-z" := (List.cons.inj (List.cons.inj eq).2).1
    contradiction
  · intro eq
    cases eq

#print axioms stripJob
#print axioms stripProgram
#print axioms stripRun
#print axioms stripSettings
#print axioms stripFlags
#print axioms stripVersion
#print axioms stripProfile
#print axioms stripTail
#print axioms stripDistinct
end DriverPcToPlaced
