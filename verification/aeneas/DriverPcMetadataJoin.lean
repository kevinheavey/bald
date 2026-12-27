import DriverPcMetadataJoinRows
import DriverPcCombinePair

/-! Compose the two normal MIR projections of bin_finish. The entry
is the supplied GNU serial state at bb213, after prior ordering.
The final edge is bb606 → bb607. Keep PcCombine's prescan contract,
PcMetadata's remaining option defaults and both projections' library
and caller boundaries. In particular, the classifier still has to
supply the lists computed here from the files. -/
open Aeneas Aeneas.Std bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan CoreLink LinkEvaluate
open DriverPositiveExample DriverRouteEvidence.Witness
namespace DriverPcMetadataJoin
open DriverPcHosts DriverPcCombine DriverPcMetadata DriverPcMetadataStorage OutputLookup
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

abbrev Handoff := Stage OutSecs Rows

/-- Use the live script plans and both mutable arguments from bb393.
The property and attribute inputs see all sections of both objects. -/
noncomputable def resume (mid : Handoff) :=
  binFinish {site with scripted := PC.program.options.script.isSome} machines
    (matchesAny [".note.gnu.property"]).length
    (matchesAny [".riscv.attributes",".ARM.attributes",".gnu.attributes"]).length
    mid.script_plans mid.outsecs mid.placements

/-- Update just the two mutable fields returned by the metadata
projection. The script plan slice is empty on this path. -/
noncomputable def marked (mid : Handoff) : Option (Handoff × List Std.U32 × DriverPcMetadata.Metadata) := do
  let .marked out rows hosted md ← resume mid | none
  return ({mid with outsecs := out, placements := rows},hosted,md)

variable {out : OutSecs} {rows : Rows} {mid : Handoff}

theorem scriptless : PC.program.options.script = none := by kernel_rfl

/-- Any projected bb393 return, including a noncanonical prescan.
Recover the actual selected flag, without requiring empty plans,
absent COMMON, or any host or metadata result as premises. -/
theorem onReturn (r : Run PC.program out rows)
    {pre force inputs hasCommon plans}
    (ret : bin_finish out rows out.secs.val.length pre force inputs hasCommon plans = some mid) :
    inputs = [] ∧ hasCommon = false ∧ plans = [] ∧
    (∃ large d, prepare inputs pre = some (large,d) ∧
      mid = {emptyResult out rows 3 with many_merge_frags := d.many_merge_frags}) ∧
    mid.outsecs = out ∧ mid.placements = rows ∧ mid.script_plans = [] ∧
    resume mid = some (.marked out rows [] absent) ∧
    marked mid = some (mid,[],absent) := by
  obtain ⟨a,b,c,l,d,sel,eq⟩ := on_return ret
  rw [show out.secs.val.length = 3 by rw [r.exact.1.secs]; rfl] at eq
  refine ⟨a,b,c,⟨l,d,sel,eq⟩,?_,?_,?_,?_⟩
  · rw [eq]; rfl
  · rw [eq]; rfl
  · rw [eq]; rfl
  have done : resume mid = some (.marked out rows [] absent) := by
    rw [resume,scriptless,eq]
    exact DriverPcMetadata.preserved r
  refine ⟨done,?_⟩
  rw [marked,done,eq]
  rfl

/-- Identify arbitrary marked outputs. The ids, offsets and omitted
slots all belong to the actual post-commons placement slices. -/
theorem onMarked (r : Run PC.program out rows) {pre force inputs hasCommon plans}
    (ret : bin_finish out rows out.secs.val.length pre force inputs hasCommon plans = some mid)
    {after placements hosted md}
    (exit : resume mid = some (.marked after placements hosted md)) :
    after = out ∧ placements = rows ∧ hosted = [] ∧ md = DriverPcMetadata.absent ∧
    geometry after = [(0,9,6),(0,2,3),(0,0,3)] ∧ DataRows placements ∧
    placements.map (·.val) = arenas ∧ State after finalRows ∧ Tables after placements ∧
    (names.filterMap fun n => (bound after n).map (·.val)) = [2] ∧
    (bound after (literal ".data")).map (·.val) = some 1 ∧
    (after.secs.val[2]?).map (·.size) = some 0#u64 ∧ bound after frame = none := by
  obtain ⟨_,_,_,_,o,p,s,_⟩ := onReturn r ret
  rw [resume,scriptless,o,p,s] at exit
  obtain ⟨rfl,rfl,h,m,g,dataRows⟩ := DriverPcMetadata.unchanged r exit
  exact ⟨rfl,rfl,h,m,g,dataRows,both r,r.exact.1,r.exact.2,lookups r⟩

/-- Construct the two calls on the same supplied storage. No return
equation is a premise. The unprescanned case executes the scan. -/
theorem through (r : Run PC.program out rows) (pre : Option Bool) (force : Bool) :
    let call := run out rows out.secs.val.length pre force pcMerge pcCommon []
    call = some (emptyResult out rows 3) ∧
    call.bind resume = some (.marked out rows [] absent) ∧
    call.bind marked = some (emptyResult out rows 3,[],absent) := by
  have ret := pair r pre force
  obtain ⟨_,_,_,_,_,_,_,a,b⟩ := onReturn r ret
  dsimp only
  rw [ret]
  exact ⟨rfl,a,b⟩

#print axioms scriptless
#print axioms onReturn
#print axioms onMarked
#print axioms through
end DriverPcMetadataJoin
