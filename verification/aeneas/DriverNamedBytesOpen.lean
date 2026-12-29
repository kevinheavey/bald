import DriverNamedBytesCommit

/-! On a committed disk, instantiate the header and PC32 contracts
only for calls that actually returned. No job trace is an input. -/
namespace DriverNamedBytes
open LinkReference.Equivalence LinkRoutes DriverProductionOutcome
open DriverCommittedField DriverProductionPublish DriverDeliveredHeaders
open DriverProductionHeaders DriverFieldTransfer.Controls
open Aeneas.Std Aeneas.Std.Result bald_output_apply_x86_64_section

attribute [local instance] DriverFieldTransfer.Controls.instForeignCallsUnit_driverFieldTransferControls

variable {i : BaldStage.Inner} {σ : Type} [bald_output_apply_types.Foreign σ]
  (c : Calls (i.types σ))
local notation "driver" => route (i := between i σ) c BaldStage.Settings.finish

/-- A contract for returned stores, independent of the final image,
publication and reader. The row determines the value of the edit. -/
def StoresAt (ν τ : Type) [bald_output_notes.Foreign ν] [bald_output_section_headers.Foreign τ]
    (par : Par) (x : BaldStage.Program σ) (l : BaldStage.Sections × BaldStage.Addresses)
    (p : Nat) : Prop :=
  ∀ n one frames tables headers,
    Static (i := between i σ) c (x.inner (i := i)) l n one frames tables headers →
    ∃ (plan : DriverWriters.Plan) (M I : Bool) (u : Slice U8) (before later : Stores)
      (w : HeaderStage.Work) (sym : Stores),
      plan.size = n ∧ plan.Facts (DriverWriters.groups one [] frames tables headers) ∧
      row.Section.row M false I lookup sec () false src record = ok (.Ok false,(),false,u) ∧
      one.inputs = before ++ contribution p src (fieldPiece 3 u) ++ later ∧
      p+8 ≤ n ∧ (∀ z ∈ later, z.1 < p ∨ p+8 ≤ z.1) ∧
      HeaderClaims.Ready τ x.settings w l.1 l.2 n ∧
      (∀ y ∈ sym, w.base.val ≤ y.1) ∧
      Records (i := between i σ) ν τ par w sym (intermediate n one frames)
        c (x.inner (i := i)) l

/-- The name and policy are projections of the selected settings.
The named lookup, write, actual Bald link and opened file all use the
same bytes. The other directory entries are preserved. -/
theorem named (look : BaldStage.Lookup)
    (path : BaldStage.Settings → String) (fatal : BaldStage.Settings → Bool)
    {files args} (x : BaldStage.Program σ) {t} {l : BaldStage.Sections × BaldStage.Addresses}
    (chosen : (driven driver).select files args = some (x.inner (i := i)))
    (scanned : (driven driver).scan (x.inner (i := i)) = some t)
    (placed : (driven driver).place (x.inner (i := i)) t = some l)
    (off : x.settings.finish.buildId = none)
    (staticMode : ∀ ds, c.dynamic x.settings x.files x.binding l.1 l.2 = some ds → ds = [])
    {ν τ : Type} [bald_output_notes.Foreign ν] [bald_output_section_headers.Foreign τ]
    {par : Par} {p : Nat} (g : NoteBytes.Grows ν)
    (sites : LayoutStage.Sited l.1.outputs l.2) (alone : LayoutStage.Alone l.2)
    (stores : StoresAt (i := i) c ν τ par x l p)
    {fs out : Publish.Disk} {working : String} {count : U64} {renameOk : Bool}
    (distinct : path x.settings ≠ working) (fresh : fs (path x.settings) = none)
    (done : run fs working (path x.settings) (fatal x.settings) count renameOk
      (BaldStage.driven (i := i) (σ := σ) driver look |>.link files args) = some out) :
    renameOk = true ∧ (fatal x.settings = false ∨ count = 0#u64) ∧
    (∀ q, q ≠ working → q ≠ path x.settings → out q = fs q) ∧
    out (path x.settings) = (driven driver).write (x.inner (i := i)) t l ∧
    out (path x.settings) = (BaldStage.driven (i := i) (σ := σ) driver look |>.link files args) ∧
    ∃ b, Named out working (path x.settings) l.2 p b := by
  rw [BaldStage.driven_link (i := i) (σ := σ) driver look files args] at done ⊢
  obtain ⟨renamed,quiet,gone,frame,same,b,one,fr,ts,hs,shown,calls,⟨ticks,log,exec⟩,_⟩ :=
    commit (i := between i σ) c BaldStage.Settings.finish path fatal chosen scanned placed off
      staticMode distinct fresh done
  obtain ⟨plan,M,I,u,before,later,w,sym,size,facts,ran,trace,fits,away,ready,tail,records⟩ :=
    stores _ _ _ _ _ calls
  have len : (zeros b.size).size = plan.size := by rw [size]; exact Array.size_replicate
  obtain ⟨apart,bounds⟩ := permissions facts len
  rw [len,size] at bounds
  have field := (DriverCommittedField.readback ran trace fits away apart bounds exec).2.2
  obtain ⟨_,execution⟩ := executed calls g ready sites alone tail records apart exec
  refine ⟨renamed,quiet,frame,same,(successful distinct fresh done).2.1,b,shown,gone,field,?_⟩
  intro data found point
  obtain rfl : data = b := Option.some.inj (found.symm.trans shown)
  obtain ⟨f,ok,eq,start,tags,entries,loads⟩ := opened execution g point
  exact ⟨f,ok,eq,eq.symm ▸ field,start,tags,entries,loads⟩

#print axioms named
end DriverNamedBytes
