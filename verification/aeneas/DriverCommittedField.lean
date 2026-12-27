import DriverCommittedFieldRead
import DriverCommittedFieldRoute
import BaldDriver
import DriverRouteEvidence

/-! A PC32 field in the named output of the ordinary static route.
Selection, placement, the callee traces (including which share they
dispatch), and the correspondence of command settings are inputs.
Neither a complete writer result nor successful publication is an input. -/
namespace DriverCommittedField
open LinkReference LinkReference.Equivalence LinkRoutes DriverProductionOutcome
open DriverProductionPublish DriverSharedDispatch bald_output_apply_types
open DriverFieldTransfer.Controls Aeneas.Std Aeneas.Std.Result bald_output_apply_x86_64_section

attribute [local instance] DriverFieldTransfer.Controls.instForeignCallsUnit_driverFieldTransferControls

/-- Reindex BaldDriver's intermediate types for the generic criterion. -/
abbrev between (i : BaldStage.Inner) (σ : Type) [bald_output_apply_types.Foreign σ] : Between :=
  ⟨BaldStage.Settings,List (Sequence.Tree BaldStage.Given),ByteArray × bald_output_apply_types.bald_input_origin.Origin,
   BaldStage.Parsed σ,i.Dropped,i.Shards,i.Edges,i.Winners,BaldStage.Binding σ,
   i.Marks,i.Classes,i.Bin,i.References,i.Slots,i.Placed,i.Shape,BaldStage.Sections,
   BaldStage.Addresses,i.Hints⟩

variable {i : BaldStage.Inner} {σ : Type} [bald_output_apply_types.Foreign σ] (c : Calls (i.types σ))
local notation "driver" => route (i := between i σ) c BaldStage.Settings.finish

/-- Every completed job schedule, including those with idle workers.
The address of the live instruction is fixed by the translated row.
The file position p comes from the input job's actual copy and edits.
For the example share at 4096 the displacement starts at 4099. -/
theorem committed (look : BaldStage.Lookup)
    {files args j layout}
    (command : DriverRouteEvidence.CommandFacts .gnu files args j layout)
    (ordinaryRoute : DriverRouteEvidence.Ordinary j layout)
    (named : BaldStage.Settings → String) (fatal : BaldStage.Settings → Bool)
    (x : BaldStage.Program σ) {t} {l : BaldStage.Sections × BaldStage.Addresses}
    (chosen : (driven driver).select files args = some (x.inner (i := i)))
    (scanned : (driven driver).scan (x.inner (i := i)) = some t)
    (placed : (driven driver).place (x.inner (i := i)) t = some l)
    (destination : named x.settings = j.output) (policy : fatal x.settings = j.loading.missing.fatal)
    (off : x.settings.finish.buildId = none)
    {plan : DriverWriters.Plan} {one : Content} {frames tables headers : Stores}
    (calls : Static (i := between i σ) c (x.inner (i := i)) l plan.size one frames tables headers)
    (facts : plan.Facts (DriverWriters.groups one [] frames tables headers))
    {M I : Bool} {u : Slice U8}
    (ran : row.Section.row M false I lookup sec () false src record = ok (.Ok false,(),false,u))
    {p : Nat} {before later : Stores}
    (trace : one.inputs = before ++ contribution p src (fieldPiece 3 u) ++ later)
    (fits : p+8 ≤ plan.size) (away : ∀ z ∈ later, z.1 < p ∨ p+8 ≤ z.1)
    {ts es b} (exec : DriverAppliedJobs.applyJobs (queue one frames tables headers)
      (zeros plan.size) ts = some (es,b))
    {fs : Publish.Disk} {working : String}
    (distinct : j.output ≠ working) (fresh : fs j.output = none)
    (count : U64) (renameOk : Bool) :
    DriverRouteEvidence.next layout = .settled ∧
    DriverSharedDispatch.published (queue one frames tables headers) (zeros plan.size) = .ok b.data.toList ∧
    DriverSharedDispatch.published (stages one frames tables headers) (zeros plan.size) = .ok b.data.toList ∧
    Delivered fs working j.output j.loading.missing.fatal count renameOk
      (BaldStage.driven (i := i) (σ := σ) driver look |>.link files args) b (Field p) := by
  have size : (zeros plan.size).size = plan.size := by simp [zeros,ByteArray.size]
  obtain ⟨apart,bounds⟩ := permissions facts size
  rw [size] at bounds
  obtain ⟨five,six,read⟩ := readback ran trace fits away apart bounds exec
  refine ⟨DriverRouteEvidence.settled command ordinaryRoute,five,six,?_⟩
  rw [BaldStage.driven_link (i := i) (σ := σ) driver look files args,← destination,← policy]
  exact deliverScheduled (i := between i σ) (c := c) BaldStage.Settings.finish named fatal
    chosen scanned placed off calls apart exec (destination.symm ▸ distinct) (destination.symm ▸ fresh)
    count renameOk read

/-- Read the field from the returned disk without naming the scheduled
image or supplying a readback equality. -/
theorem Delivered.named {fs out : Publish.Disk} {working path : String}
    {fatal renameOk : Bool} {count : U64} {result b p}
    (delivery : Delivered fs working path fatal count renameOk result b (Field p))
    (done : run fs working path fatal count renameOk result = some out) :
    ∃ bytes, out path = some bytes ∧ Field p bytes ∧ out working = none := by
  obtain ⟨shown,read,gone,_⟩ := delivery.2.2.2.2 out done
  exact ⟨b,shown,read b shown,gone⟩

#print axioms committed
#print axioms Delivered.named
end DriverCommittedField
