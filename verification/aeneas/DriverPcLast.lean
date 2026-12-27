import DriverPcLastTransfer
import DriverPcLastProfile

/-! GNU PC32, serial section and placement projection. Feed the checked
arguments into the metadata interval, then use its actual exit for
the remaining bin_finish calls. The two MIR producers number the same
call differently (stable 606 → 607, nightly 1029 → 1030). -/
open Aeneas Aeneas.Std
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open DriverPositiveExample DriverRouteEvidence.Witness
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
namespace DriverPcLast
open DriverPcHosts DriverPcMetadata
open DriverPcLastProfile (profile mergeSections)

/-- Relate the projected inputs to the actual operands of the return
path. Here the property list is selected from all fourteen raw section
headers. The no-script plan arm is taken before constructing BinCore.
The prefix must carry this empty vector to the metadata interval. -/
def Entry (out : OutSecs) (rows : Rows) (scripted : Bool) : Prop :=
  site.scripted = scripted ∧ wires = true ∧
  machines = [62,62] ∧ j1.finish.buildId = none ∧
  ∃ ps props, plans scripted = some ps ∧ propertyInputs = some props ∧
    ps = [] ∧ props = [] ∧ DriverPcMetadataStorage.mark ps out = some out ∧
    binFinish site machines props.length
      (matchesAny [".riscv.attributes",".ARM.attributes",".gnu.attributes"]).length
      ps out rows = interval site out rows

theorem entry {out rows} (r : Run PC.program out rows) : Entry out rows false := by
  refine ⟨flags.1,wired,rawFiles.2.2.1,command.2.1,[],[],emptyPlans.1,properties,rfl,rfl,
    (DriverPcMetadataStorage.storage r).2.2,?_⟩
  rw [interval,noInputs.1]

/-- Use the same decoded bits for the input plans, the branch
certificate and the returned record, including the GNU merge bit. -/
theorem fromProfile {out rows scripted emptyLines fragment force version on}
    (r : Run PC.program out rows)
    (parsed : profile args PC.program.options.script.isSome =
      some (scripted,emptyLines,fragment,force,version))
    (mode : mergeSections PC.program.options.lazy = some on) :
    force = false ∧ version = false ∧ DriverPcFinalBin.orderedOrphans on = some false ∧
    Entry out rows scripted ∧ interval site out rows = some (.marked out rows [] absent) ∧
    ∃ b, Tail out rows [] absent on emptyLines fragment b := by
  rw [DriverPcLastProfile.pc] at parsed
  cases parsed
  rw [DriverPcLastProfile.merge.1] at mode
  cases mode
  exact ⟨rfl,rfl,DriverPcLastProfile.merge.2,entry r,preserved r,
    (transfer r (preserved r) true).2.2⟩

/-- No caller-provided keep bits, branch outcomes, second Run, field
equality, layout success or nonempty premise. A changed build ID
instead reaches build_id_note and never supplies this marked exit. -/
theorem last {out rows} (r : Run PC.program out rows) :
    ∃ scripted emptyLines fragment on,
      profile args PC.program.options.script.isSome = some (scripted,emptyLines,fragment,false,false) ∧
      mergeSections PC.program.options.lazy = some on ∧
      DriverPcFinalBin.orderedOrphans on = some false ∧ Entry out rows scripted ∧
      interval site out rows = some (.marked out rows [] absent) ∧
      interval {site with buildId := true} out rows = some (.buildId out rows) ∧
      ∃ b, Tail out rows [] absent on emptyLines fragment b ∧ b.placements[1]? ≠ none := by
  obtain ⟨_,_,ord,e,h,b,t⟩ := fromProfile r DriverPcLastProfile.pc DriverPcLastProfile.merge.1
  refine ⟨false,true,false,true,DriverPcLastProfile.pc,DriverPcLastProfile.merge.1,
    ord,e,h,(buildIdStops r).1,b,t,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ready⟩ := t
  exact needsBoth ready

/-- Consume the second conjunct of DriverPcMetadataJoin.through
directly. The upstream call can include the prescan and commons.
No equality of final records or second Run is required. -/
theorem onMarked {out rows} (r : Run PC.program out rows)
    {call : Option DriverPcMetadata.Exit}
    (exit : call = some (.marked out rows [] absent)) :
    ∃ b, call.bind (resume site true false) = some b ∧
      DriverPcFinalBin.binFinish true out rows = some b ∧
      b.outsecs = out ∧ b.placements = rows ∧
      Tail out rows [] absent true true false b ∧ Ready b := by
  obtain ⟨_,_,_,_,h,b,t⟩ := fromProfile r DriverPcLastProfile.pc DriverPcLastProfile.merge.1
  have tailProof := t
  obtain ⟨_,_,_,_,_,result,same,placed,_,_,_,_,ready⟩ := t
  rw [exit.trans h.symm,joined r h true]
  exact ⟨b,result,result,same,placed,tailProof,ready⟩

theorem pc :
    (Command.interpret args : Snapshot _).run PC.files = .ok stateOf ∧
    stateOf.job = j1 ∧ go (System.program j1) PC.files = .ok PC.program ∧
    PC.program.options.script = none ∧
    ∃ out rows b, Run PC.program out rows ∧
      profile args PC.program.options.script.isSome = some (false,true,false,false,false) ∧
      mergeSections PC.program.options.lazy = some true ∧ Entry out rows false ∧
      interval site out rows = some (.marked out rows [] absent) ∧
      (interval site out rows).bind (resume site true false) = some b ∧
      Tail out rows [] absent true true false b ∧ b.outsecs = out ∧
      b.placements = rows ∧ Ready b := by
  obtain ⟨out,rows,r,_⟩ := serial
  obtain ⟨b,result,_,same,placed,t,ready⟩ := onMarked r (preserved r)
  exact ⟨DriverPcWritable.request.1,DriverPcWritable.request.2.1,DriverPcWritable.request.2.2.1,
    DriverPcLastProfile.direct.2.2.1,out,rows,b,r,DriverPcLastProfile.pc,DriverPcLastProfile.merge.1,
    entry r,preserved r,result,t,same,placed,ready⟩

#print axioms entry
#print axioms fromProfile
#print axioms last
#print axioms onMarked
#print axioms pc
end DriverPcLast
