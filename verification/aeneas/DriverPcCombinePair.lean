import DriverPcCombine
import DriverPcCombinePairInput
import DriverPcHostsVector
import DriverPcHostsGeometry

/-! Specialize the bin_finish projection to the two PC32 objects.
Use the host tables as the state at entry to this range. Identification
of that state with the preceding driver calls, transfer of the raw
exclusions to the Rust classifier and resolution, the empty dedup
product on the prescanned route, and correspondence of command settings
to Rust are upstream boundaries. The reference job and both input byte
arrays are fixed. -/
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan CoreLink LinkEvaluate
open DriverPositiveExample DriverRouteEvidence.Witness
namespace DriverPcCombine
open DriverPcHosts
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem pair {out rows} (r : Run PC.program out rows) (pre : Option Bool) (forceCommon : Bool) :
    run out rows out.secs.val.length pre forceCommon pcMerge pcCommon [] =
      some (emptyResult out rows 3) := by
  have count : out.secs.val.length = 3 := by rw [r.exact.1.secs]; rfl
  rw [pc_inputs.1,pc_inputs.2,count]
  exact combine out rows 3 pre forceCommon

/-- The same three full host records and six row assignments work for
either value of force_common and every covered prescan choice. -/
theorem pc_pair :
    DriverGnuDomain.Domain PC.files args ∧
    DriverGnuDomain.inv.select args = .ok (⟨.bfd,false⟩,args) ∧
    (Command.interpret args : Snapshot _).run PC.files = .ok stateOf ∧
    stateOf.job = j1 ∧ go (System.program j1) PC.files = .ok PC.program ∧
    PC.program.options.machine = .x86 ∧ PC.program.options.kind = .exec ∧
    PC.program.options.script = none ∧ PC.program.options.gc = false ∧
    Geometry.ReadsAll PC.first left ∧ Geometry.ReadsAll LinkShared.second right ∧
    ∃ out rows, Run PC.program out rows ∧
      ∀ (pre : Option Bool) (forceCommon : Bool),
        let result := emptyResult out rows 3
        run out rows out.secs.val.length pre forceCommon pcMerge pcCommon [] = some result ∧
        result.outsecs = out ∧ result.placements = rows ∧
        State result.outsecs finalRows ∧ Tables result.outsecs result.placements ∧
        (vector result.outsecs).val.map (fun s => (OutputNames.bytes s.name,s.sh_type.val,s.flags.val,
          s.align.val,s.size.val,s.inputs.val)) =
          [(LinkReserved.ascii ".text",1,6,1,9,1),(LinkReserved.ascii ".data",1,3,1,2,1),
           (LinkReserved.ascii ".bss",8,3,1,0,1)] := by
  obtain ⟨cmd,job,program,_,_,_,exec,_⟩ := DriverPcWritable.request
  obtain ⟨out,rows,r,s,t⟩ := serial
  exact ⟨DriverGnuDomain.pc,DriverGnuDomain.profile DriverGnuDomain.pc,cmd,job,program,
    by kernel_rfl,exec,by kernel_rfl,by kernel_rfl,Geometry.headers.1,Geometry.headers.2,
    out,rows,r,fun pre forceCommon => ⟨pair r pre forceCommon,rfl,rfl,s,t,(projected r).2.2⟩⟩

#print axioms pair
#print axioms pc_pair
end DriverPcCombine
