import DriverPlacedCommitTrace
import DriverPlacedCommitReader
import DriverPlacedCommitCommand

/-! The same one-job queue gives the link result and the header execution.
A joined schedule exists, and every completed schedule has this result. -/
open Aeneas Aeneas.Std LinkRoutes HeaderStage
open LinkReference.Equivalence DriverPositiveExample
open DriverPlacedWord DriverAppliedWord DriverProductionPublish DriverProductionOutcome
open DriverSharedDispatch DriverDeliveredHeaders DriverCommittedField
namespace DriverPlacedCommit

variable {i : BaldStage.Inner} {α : Type} [SharedTypes.Foreign α]
  {ν τ : Type} [bald_output_notes.Foreign ν] [bald_output_section_headers.Foreign τ]
  {δ β σ L : Type} [bald_output_header_layout.Foreign δ]
  [bald_output_content_validate.Foreign β] [bald_output_apply_x86_64_section.Foreign σ]
  [bald_output_apply_x86_64_section.ForeignCalls σ]
  {header : HeaderHandover.Layout (σ := δ)} {seed initial still protect}
  {s : BaldStage.Sections} {a : BaldStage.Addresses} {t : Host} {site : CopySite β}
  {n : Nat} {w : Work} {u : Slice Std.U8} {rest sym : Stores} {par : Par}
  {c : Calls (i.types α)} {x : BaldStage.Program α}

local notation "driver" => route (i := between i α) c BaldStage.Settings.finish

structure Selected (strip : Bool) (c : Calls (i.types α)) (x : BaldStage.Program α)
    (s : BaldStage.Sections) (a : BaldStage.Addresses) : Prop where
  chosen : (driven (route (i := between i α) c BaldStage.Settings.finish)).select PC.files
    (args strip) = some (x.inner (i := i))
  placed : ∃ k, (driven (route (i := between i α) c BaldStage.Settings.finish)).scan
    (x.inner (i := i)) = some k ∧ (driven (route (i := between i α) c BaldStage.Settings.finish)).place
      (x.inner (i := i)) k = some (s,a)
  mode : x.settings.finish = (job strip).finish

def Published (c : Calls (i.types α)) (x : BaldStage.Program α) (s : BaldStage.Sections)
    (a : BaldStage.Addresses) (n : Nat) (t : Host) (v : Std.U64) (u : Slice Std.U8)
    (rest : Stores) (fs : Publish.Disk) (working : String) (count : Std.U64) (renameOk : Bool)
    (result : Option ByteArray) : Prop :=
  let one := content t u rest
  DriverRouteEvidence.next DriverRouteEvidence.Witness.layout = .settled ∧
  ∃ tables headers b,
    Static (i := between i α) c (x.inner (i := i)) (s,a) n one [] tables headers ∧
    (∃ ticks log, DriverAppliedJobs.applyJobs (queue one [] tables headers) (zeros n) ticks =
      some (log,b)) ∧
    (∀ ticks log bytes, DriverAppliedJobs.applyJobs (queue one [] tables headers) (zeros n) ticks =
      some (log,bytes) → bytes = b) ∧
    DriverSharedDispatch.published (queue one [] tables headers) (zeros n) = .ok b.data.toList ∧
    DriverSharedDispatch.published (stages one [] tables headers) (zeros n) = .ok b.data.toList ∧
    Stage.headers c (x.inner (i := i)) s a (intermediate n one []) = some b ∧
    Outcome fs working "out" false count renameOk result a t.offset.val b ∧
    ((∃ out, run fs working "out" false count renameOk result = some out ∧
      Named out working "out" a t.offset.val b ∧ ReadAt out "out" a t v u b) ↔ renameOk = true) ∧
    (∀ out, run fs working "out" false count renameOk result = some out →
      ReadAt out "out" a t v u b)

open bald_output_apply_x86_64_section

set_option maxHeartbeats 1800000 in
theorem publish {look : Lookups L} {l : L} {S : Section (σ := σ)} {v : Std.U64}
    (frame : Frame header seed initial still protect s a t site)
    (h : Emitted a t site look l S v u) (other : Remaining a t rest)
    (g : NoteBytes.Grows ν) (ready : HeaderClaims.Ready τ x.settings w s a n)
    (none_ : s.note = none) (empty : s.metadata = [])
    (symbols : ∀ y ∈ sym, w.base.val ≤ y.1 ∧ y.1 < n)
    (calls : CallsAt (i := i) ν τ par w sym c x s a n t u rest)
    {strip : Bool} (picked : Selected (i := i) strip c x s a) (lookup : BaldStage.Lookup)
    {fs : Publish.Disk} {working : String}
    (distinct : "out" ≠ working) (fresh : fs "out" = none)
    (count : Std.U64) (renameOk : Bool) :
    Published (i := i) c x s a n t v u rest fs working count renameOk
      (BaldStage.driven (i := i) (σ := α) driver lookup |>.link PC.files (args strip)) := by
  obtain ⟨room,away,ts,hs,st,apart,bounds⟩ :=
    trace frame h other g ready none_ empty symbols calls
  obtain ⟨ticks,log,exec⟩ := orderly (zeros n) (content t u rest) ts hs
  obtain ⟨five,six,field⟩ := backing h room away apart bounds exec
  obtain ⟨sites,alone,_⟩ := placement frame
  obtain ⟨last,execution⟩ := executed st g ready sites alone (fun y m => (symbols y m).1)
    calls.records apart exec
  obtain ⟨facts,ordinary,_,_,noId,_⟩ := command strip
  obtain ⟨k,scan,placed⟩ := picked.placed
  have off : x.settings.finish.buildId = none := by rw [picked.mode,noId]
  rw [BaldStage.driven_link (i := i) (σ := α) driver lookup PC.files (args strip)]
  have delivery := deliverScheduled (i := between i α) (c := c) BaldStage.Settings.finish
    (fun _ => "out") (fun _ => false) picked.chosen scan placed off st apart exec
    distinct fresh count renameOk (field := Field t.offset.val) field
  have result := outcome g execution delivery
  refine ⟨DriverRouteEvidence.settled facts ordinary,ts,hs,_,st,⟨ticks,log,exec⟩,?_,
    five,six,last,result,?_,?_⟩
  · intro ticks' log' bytes run'
    exact Option.some.inj ((scheduled st apart run' k).symm.trans (scheduled st apart exec k))
  · constructor
    · rintro ⟨o,done,named,_⟩
      exact (result.2.1.mp ⟨o,done,named⟩).2
    intro yes
    obtain ⟨o,done,named⟩ := result.2.1.mpr ⟨.inl rfl,yes⟩
    exact ⟨o,done,named,reader h room away apart bounds exec named⟩
  · exact fun o done => reader h room away apart bounds exec (result.2.2 o done)

#print axioms publish
end DriverPlacedCommit
