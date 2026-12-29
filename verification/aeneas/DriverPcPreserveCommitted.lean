import DriverPcPreserve
import DriverCommittedFieldRead
import ContentRanges

/-! Connect validated copy jobs to the static publication on the same
execution. Dispatch supplies one copy/edit block per job. It may visit
the validated ranges in any order. -/
namespace DriverPcPreserve
open DriverCommittedField
open LinkRoutes
open DriverProductionPublish DriverSharedDispatch
open DriverFieldTransfer.Controls Aeneas.Std Aeneas.Std.Result bald_output_apply_x86_64_section

attribute [local instance] DriverFieldTransfer.Controls.instForeignCallsUnit_driverFieldTransferControls

abbrev CopyJob := bald_output_content_validate.bald_output_apply_types.Job

def start (j : CopyJob) := j.output.start.val
def len (j : CopyJob) := j.output.len.val

/-- The writer's successful local edits determine its footprint. -/
def Writes (j : CopyJob) (ws : Stores) : Prop :=
  ∃ (s : Slice U8) (ps : Apply.Pieces) (u : Slice U8),
    s.val.length = len j ∧ Apply.Stores s ps u ∧ ws = contribution (start j) s ps

theorem within {j : CopyJob} {ws : Stores} (h : Writes j ws) :
    ∀ x ∈ ws, start j ≤ x.1 ∧ x.1 < start j + len j := by
  obtain ⟨s,ps,u,size,writes,rfl⟩ := h
  rw [← size]
  exact DriverProductionPublish.interval writes

/-- These are exactly the three consecutive premises after the row
return in DriverCommittedField.committed. No later-store condition is
needed from the caller, even when the input arm includes other jobs. -/
theorem premises
    {plan : DriverWriters.Plan} {one : Content} {frames tables headers : Stores}
    (facts : plan.Facts (DriverWriters.groups one [] frames tables headers))
    {M I : Bool} {u : Slice U8}
    (ran : row.Section.row M false I lookup sec () false src record = ok (.Ok false,(),false,u))
    {jobs issued : List CopyJob} {target : CopyJob} {payload : CopyJob → Stores}
    {limit : Nat} (valid : ContentRanges.Apart jobs limit)
    (order : jobs.Perm issued)
    (writes : ∀ j ∈ jobs, j ≠ target → Writes j (payload j))
    (member : target ∈ jobs) (size : len target = 8)
    (job : payload target = contribution (start target) src (fieldPiece 3 u))
    {ts es b} (exec : DriverAppliedJobs.applyJobs (queue one frames tables headers)
      (zeros plan.size) ts = some (es,b))
    (fifo : DriverJobJoin.history 0 es = (issued.flatMap payload ++ one.notes).map some ++ [none]) :
    ∃ before later,
      one.inputs = before ++ contribution (start target) src (fieldPiece 3 u) ++ later ∧
      start target + 8 ≤ plan.size ∧
      ∀ z ∈ later, z.1 < start target ∨ start target + 8 ≤ z.1 := by
  have width : (LinkBytes.bytes src.val).data.toList.length = 8 := by
    rw [Array.length_toList]
    change (LinkBytes.bytes src.val).size = 8
    rw [LinkBytes.bytes_size]
    rfl
  have localWrites : ∀ j ∈ jobs, Writes j (payload j) := by
    intro j m
    by_cases eq : j = target
    · subst j
      exact ⟨src,fieldPiece 3 u,u,size.symm,(rowStores ran).1,job⟩
    · exact writes j m eq
  obtain ⟨before,later,trace,fits,away,_⟩ :=
    scheduled start len payload facts valid.pairs order (fun j m => within (localWrites j m))
      member width size (edits := shift (start target) (edits (fieldPiece 3 u))) job exec fifo
  exact ⟨before,later,trace,fits,away⟩

/-- The checked job list and the completed publication deliver the field
on the scheduled image. Neither the image nor the patch is reconstructed. -/
theorem publishedField
    {plan : DriverWriters.Plan} {one : Content} {frames tables headers : Stores}
    (facts : plan.Facts (DriverWriters.groups one [] frames tables headers))
    {M I : Bool} {u : Slice U8}
    (ran : row.Section.row M false I lookup sec () false src record = ok (.Ok false,(),false,u))
    {σ : Type} [bald_output_content_validate.Foreign σ] [bald_output_content_validate.ForeignCalls σ]
    {par : bald_par.Par} {jobs : Slice CopyJob} {sources} {limit : Usize}
    (whole : ContentRanges.Whole jobs)
    (accepted : bald_output_content_validate.validate_jobs (σ := σ) par jobs sources limit = ok (.Ok ()))
    {issued : List CopyJob} {target : CopyJob} {payload : CopyJob → Stores}
    (order : jobs.val.Perm issued)
    (writes : ∀ j ∈ jobs.val, j ≠ target → Writes j (payload j))
    (member : target ∈ jobs.val) (size : len target = 8)
    (job : payload target = contribution (start target) src (fieldPiece 3 u))
    {ts es b} (exec : DriverAppliedJobs.applyJobs (queue one frames tables headers)
      (zeros plan.size) ts = some (es,b))
    (fifo : DriverJobJoin.history 0 es = (issued.flatMap payload ++ one.notes).map some ++ [none]) :
    published (queue one frames tables headers) (zeros plan.size) = .ok b.data.toList ∧
    published (stages one frames tables headers) (zeros plan.size) = .ok b.data.toList ∧
    Field (start target) b := by
  have valid := ContentRanges.jobs_apart par jobs sources limit whole accepted
  obtain ⟨before,later,trace,fits,away⟩ :=
    premises facts ran valid order writes member size job exec fifo
  have extent : (zeros plan.size).size = plan.size := by simp [zeros,ByteArray.size]
  obtain ⟨apart,bounds⟩ := permissions facts extent
  rw [extent] at bounds
  exact readback ran trace fits away apart bounds exec

#print axioms within
#print axioms premises
#print axioms publishedField
end DriverPcPreserve
