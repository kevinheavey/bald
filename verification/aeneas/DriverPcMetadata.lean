import DriverPcMetadataFiles
import DriverPcMetadataMir

/-! The metadata interval on the unchanged GNU PC32 host assignment.
The boundary is after commons. The caller supplies the same section
storage, placement rows and two objects here. The absent script, plans,
donors and remaining option defaults below are projected caller inputs.
The statement does not cover their construction or later empty removal. -/
open Aeneas Aeneas.Std
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open DriverPositiveExample DriverRouteEvidence.Witness
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
namespace DriverPcMetadata
open DriverPcHosts DriverPcWritable DriverPcMetadataStorage
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

noncomputable def site : Site where
  relocatable := match j1.kind with | .executable => false | _ => true
  lld := match j1.options.flavor with | some .gnu => false | _ => true
  scripted := false
  buildId := j1.finish.buildId.isSome
  orphan := 0
  package := false
  memtagMode := false
  cet := Properties.defaults
  stack := 0
  sealSet := false
  donors := 0

def interval (s : Site) (out : OutSecs) (rows : Rows) :=
  binFinish s machines (matchesAny [".note.gnu.property"]).length
    (matchesAny [".riscv.attributes",".ARM.attributes",".gnu.attributes"]).length [] out rows

def absent : Metadata := ⟨false,false,false,false,false,false,false,false⟩

private theorem settings :
    site = ⟨false,false,false,false,0,false,false,Properties.defaults,0,false,0⟩ := by
  unfold site
  rw [command.2.1,command.2.2.1,command.2.2.2]
  rfl

variable {out : OutSecs} {rows : Rows}

theorem preserved (r : Run PC.program out rows) :
    interval site out rows = some (.marked out rows [] absent) := by
  obtain ⟨h,f,m⟩ := storage r
  rw [interval,settings,rawFiles.2.2.1,noInputs.1,noInputs.2.1]
  simp [binFinish,guard,h,f,m,Properties.empty,absent]

/-- The positive case stops at the real build_id_note call, before
the callee mutates the output. -/
theorem requested (r : Run PC.program out rows) :
    interval {site with buildId := true} out rows = some (.buildId out rows) := by
  obtain ⟨h,f,_⟩ := storage r
  rw [interval,settings,rawFiles.2.2.1,noInputs.1,noInputs.2.1]
  simp [binFinish,guard,h,f,Properties.empty]

def geometry (o : OutSecs) := o.secs.val.map fun s => (s.offset.val,s.size.val,s.flags.val)

theorem unchanged (r : Run PC.program out rows) {after placements hosted metadata}
    (e : interval site out rows = some (.marked after placements hosted metadata)) :
    after = out ∧ placements = rows ∧ hosted = [] ∧ metadata = absent ∧
    geometry after = [(0,9,6),(0,2,3),(0,0,3)] ∧ DataRows placements := by
  rw [preserved r] at e
  cases e
  refine ⟨rfl,rfl,rfl,rfl,?_,r.bytes⟩
  rw [geometry,r.exact.1.secs]
  decide +kernel

theorem pc_metadata (seed : BaldStage.Addresses) :
    (Command.interpret args : Snapshot _).run PC.files = .ok stateOf ∧
    stateOf.job = j1 ∧ go (System.program j1) PC.files = .ok PC.program ∧
    ∃ out rows, Run PC.program out rows ∧ Tables out rows ∧ DataRows rows ∧
      (vector out).val = (hosts PC.program).map primary ∧
      interval site out rows = some (.marked out rows [] absent) ∧
      interval {site with buildId := true} out rows = some (.buildId out rows) ∧
      Covered seed out := by
  obtain ⟨cmd,job,program,_,_,_,o,t,r,tables,data,_,v,covered⟩ := pc_hosts seed
  exact ⟨cmd,job,program,o,t,r,tables,data,v,preserved r,requested r,covered⟩

#print axioms preserved
#print axioms requested
#print axioms unchanged
#print axioms pc_metadata
end DriverPcMetadata
