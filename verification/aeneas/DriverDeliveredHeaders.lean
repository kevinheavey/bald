import DriverDeliveredHeadersReplay
import DriverCommittedField

/-! A named file on the ordinary no-ID static route. The startup point
is a reader parameter. Both endpoints coincide, as in opened. -/
namespace DriverDeliveredHeaders
open LinkReference LinkReference.Equivalence LinkRoutes DriverProductionOutcome
open DriverProductionPublish DriverCommittedField DriverProductionHeaders
open DriverFieldTransfer.Controls Aeneas.Std Aeneas.Std.Result bald_output_apply_x86_64_section
open SystemLink.Meaning

attribute [local instance] DriverFieldTransfer.Controls.instForeignCallsUnit_driverFieldTransferControls

/-- The reader consumes the bytes found by looking up the destination.
The field is also visible in the returned file itself. -/
def Named (out : Publish.Disk) (working path : String) (a : BaldStage.Addresses)
    (p : Nat) (b : ByteArray) : Prop :=
  out path = some b ∧ out working = none ∧ Field p b ∧
  ∀ bytes, out path = some bytes → ∀ point : Nat,
    ∃ f, File.open bytes (some (point,point)) = .ok f ∧ f.bytes = bytes ∧ Field p f.bytes ∧
      f.view.start = a.entry ∧ f.view.tags = [] ∧ f.view.entries = [] ∧
      f.view.segments.filter (·.kind == 1) = a.loads.map LinkReference.Program.segment

/-- In particular this states existence, including the disk and the
reader result, exactly on the accepting side of the runtime gate. -/
def Outcome (fs : Publish.Disk) (working path : String) (fatal : Bool) (count : U64)
    (renameOk : Bool) (result : Option ByteArray) (a : BaldStage.Addresses) (p : Nat) (b : ByteArray) : Prop :=
  let actual := run fs working path fatal count renameOk result
  Delivered fs working path fatal count renameOk result b (Field p) ∧
  ((∃ out, actual = some out ∧ Named out working path a p b) ↔
    (fatal = false ∨ count = 0#u64) ∧ renameOk = true) ∧
  ∀ out, actual = some out → Named out working path a p b

theorem outcome {ν τ : Type} [bald_output_notes.Foreign ν] [bald_output_section_headers.Foreign τ]
    {par : Par} {x s a old b} (g : NoteBytes.Grows ν)
    (execution : Execution ν τ par x s a old b)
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
    obtain ⟨f,ok,eq,start,tags,entries,loads⟩ := opened execution g point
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
    {ν τ : Type} [bald_output_notes.Foreign ν] [bald_output_section_headers.Foreign τ]
    {par : Par} {w : HeaderStage.Work} {sym : Stores}
    (g : NoteBytes.Grows ν) (ready : HeaderClaims.Ready τ x.settings w l.1 l.2 plan.size)
    (sites : LayoutStage.Sited l.1.outputs l.2) (alone : LayoutStage.Alone l.2)
    (laterSym : ∀ y ∈ sym, w.base.val ≤ y.1)
    (recorded : Records (i := between i σ) ν τ par w sym (intermediate plan.size one frames)
      c (x.inner (i := i)) l)
    {fs : Publish.Disk} {working : String}
    (distinct : j.output ≠ working) (fresh : fs j.output = none)
    (count : U64) (renameOk : Bool) :
    DriverRouteEvidence.next layout = .settled ∧
    Stage.headers c (x.inner (i := i)) l.1 l.2 (intermediate plan.size one frames) = some b ∧
    Outcome fs working j.output j.loading.missing.fatal count renameOk
      (BaldStage.driven (i := i) (σ := σ) driver look |>.link files args) l.2 p b := by
  obtain ⟨settled,_,_,delivery⟩ := DriverCommittedField.committed (i := i) (σ := σ) c look
    command ordinaryRoute named fatal x chosen scanned placed destination policy off calls facts
    ran trace fits away exec distinct fresh count renameOk
  obtain ⟨last,execution⟩ := executed calls g ready sites alone laterSym recorded facts.apart exec
  exact ⟨settled,last,outcome g execution delivery⟩

#print axioms outcome
#print axioms delivered
end DriverDeliveredHeaders
