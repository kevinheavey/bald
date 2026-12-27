import DriverNoNoteOpenRecords
import DriverDeliveredHeaders

/-! Keep the actual PC32 and runtime premises of DriverDeliveredHeaders.
Recover the named-file conclusion using the very same bytes opened by
the no-note execution. -/
namespace DriverNoNoteOpen
open DriverDeliveredHeaders
open scoped DriverStaticRows
open LinkReference LinkReference.Equivalence LinkRoutes DriverProductionOutcome
open DriverProductionPublish DriverCommittedField DriverProductionHeaders
open DriverFieldTransfer.Controls Aeneas.Std Aeneas.Std.Result bald_output_apply_x86_64_section
open SystemLink.Meaning

attribute [local instance] DriverFieldTransfer.Controls.instForeignCallsUnit_driverFieldTransferControls

theorem namedOutcome {a b} (reads : Opens a b)
    {fs working path fatal count renameOk result p}
    (delivery : Delivered fs working path fatal count renameOk result b (Field p)) :
    Outcome fs working path fatal count renameOk result a p b := by
  have atName : ∀ out, run fs working path fatal count renameOk result = some out →
      Named out working path a p b := by
    intro out done
    obtain ⟨bytes,shown,field,gone⟩ := delivery.named done
    have same := (delivery.2.2.2.2 out done).1
    obtain rfl : bytes = b := Option.some.inj (shown.symm.trans same)
    refine ⟨shown,gone,field,?_⟩
    intro data found point
    obtain rfl : data = bytes := Option.some.inj (found.symm.trans shown)
    obtain ⟨f,ok,eq,start,tags,entries,loads⟩ := reads point
    exact ⟨f,ok,eq,eq.symm ▸ field,start,tags,entries,loads⟩
  refine ⟨delivery,?_,atName⟩
  rw [← delivery.2.2.1,Option.isSome_iff_exists]
  exact ⟨fun ⟨o,h,_⟩ => ⟨o,h⟩,fun ⟨o,h⟩ => ⟨o,h,atName o h⟩⟩

variable {i : BaldStage.Inner} {σ : Type} [bald_output_apply_types.Foreign σ] (c : Calls (i.types σ))
local notation "driver" => route (i := between i σ) c BaldStage.Settings.finish

/-- Selection, scan, placement and callee traces are inputs. The
scheduler result fixes both the PC32 read and the header execution. -/
theorem delivered (look : BaldStage.Lookup)
    {files args j layout}
    (command : DriverRouteEvidence.CommandFacts .gnu files args j layout)
    (ordinaryRoute : DriverRouteEvidence.Ordinary j layout)
    (named : BaldStage.Settings → String) (fatal : BaldStage.Settings → Bool)
    (x : BaldStage.Program σ) {t} {l : BaldStage.Sections × BaldStage.Addresses}
    (chosen : (driven driver).select files args = some (x.inner (i := i)))
    (scanned : (driven driver).scan (x.inner (i := i)) = some t)
    (placed : (driven driver).place (x.inner (i := i)) t = some l)
    (destination : named x.settings = j.output) (policy : fatal x.settings = j.loading.missing.fatal)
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
    {ν : Type} [bald_output_notes.Foreign ν]
    {par : Par} {w : HeaderStage.Work} {sym : Stores}
    (h : DriverHeaderTail.Joined x.settings l.1 w plan.size)
    (ready : HeaderClaims.Ready DriverStaticRows.Bound x.settings w l.1 l.2 plan.size)
    (sites : LayoutStage.Sited l.1.outputs l.2) (alone : LayoutStage.Alone l.2)
    (laterSym : ∀ y ∈ sym, w.base.val ≤ y.1)
    (recorded : Records (i := between i σ) ν DriverStaticRows.Bound par w sym (intermediate plan.size one frames)
      c (x.inner (i := i)) l)
    {fs : Publish.Disk} {working : String}
    (distinct : j.output ≠ working) (fresh : fs j.output = none)
    (count : U64) (renameOk : Bool) :
    DriverRouteEvidence.next layout = .settled ∧
    Stage.headers c (x.inner (i := i)) l.1 l.2 (intermediate plan.size one frames) = some b ∧
    one.notes = [] ∧ DriverJobJoin.history 1 es = [none] ∧
    DriverJobJoin.history 0 es = one.inputs.map some ++ [none] ∧
    Execution ν DriverStaticRows.Bound par x.settings l.1 l.2 (intermediate plan.size one frames) b ∧
    Readback l.2 b ∧ Opens l.2 b ∧
    Outcome fs working j.output j.loading.missing.fatal count renameOk
      (BaldStage.driven (i := i) (σ := σ) driver look |>.link files args) l.2 p b := by
  obtain ⟨settled,_,_,delivery⟩ := DriverCommittedField.committed (i := i) (σ := σ) c look
    command ordinaryRoute named fatal x chosen scanned placed destination policy h.off calls facts
    ran trace fits away exec distinct fresh count renameOk
  obtain ⟨empty,noteJobs,inputJobs,last,_,execution,readback,reads⟩ :=
    scheduled (i := i.types σ) (c := c) (z := x.inner (i := i)) (l := l)
      (ν := ν) (par := par) (sym := sym) calls.contents calls.symbols calls.front
      h ready sites alone laterSym recorded facts exec
  exact ⟨settled,last,empty,noteJobs,inputJobs,execution,readback,reads,namedOutcome reads delivery⟩

#print axioms namedOutcome
#print axioms delivered
end DriverNoNoteOpen
