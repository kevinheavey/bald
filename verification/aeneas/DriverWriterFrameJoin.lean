import DriverWriterFrameJoinBridge
import DriverWriterFrameJoinBorrow

/-! The frame side is skipped by write_sections. We separately prove
that a call on this image with the projected EhLayout would return
unchanged. Neither this hypothetical success nor the result of
content_side is an input to the branch. -/
open Aeneas Aeneas.Std Result LoadStage HeaderHandover
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
open DriverProductionFramesCollect
namespace LinkReference.Equivalence.DriverWriterFrameJoin
open DriverWriterAbsent DriverProductionSlots DriverProductionObserve.WriterShortcut
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

variable {σ τ δ α ρ υ : Type}
  [bald_reloc_scan_x86_64.Foreign σ] [bald_reloc_scan_x86_64.Calls σ]
  [bald_layout_ifunc_aliases.Foreign τ] [bald_output_header_layout.Foreign δ]
  [bald_eh_frame.Foreign ρ] [bald_eh_frame.Calls ρ]
  [bald_output_apply_eh.Foreign υ] [bald_output_apply_eh.Calls υ]
  {p : BaldStage.Program σ} {jobs : Jobs σ} {flags : Slice Std.U8}
  {files : DriverNoIPLT.Files (τ := τ)} {out : OutSecs} {ps : DriverWriterAbsent.Places}
  {order : Slice LoadBody.Id} {ys : Slice Step.Section} {x : Layout (σ := δ)}

def image (bytes : Slice Std.U8) : FrameSections.Image :=
  { bytes := { ptr := bytes, len := UScalar.ofNatCore bytes.val.length (by have := bytes.property; scalar_tac), borrow := () } }

/-- The same caller slice is supplied to both projections. The foreign
callback environment is indexed by the program, the placed rows and
the returned layout, not by the surrounding layout before attachment. -/
def Shortcut (p : BaldStage.Program σ) (s : BaldStage.Sections) (y : Layout (σ := δ))
    (par : bald_par.Par) (bytes : Slice Std.U8) : Prop :=
  Absent (fields y) ∧
  ∀ {I E A : Type} (serial : Bool)
    (calls : BaldStage.Program σ → BaldStage.Sections → Layout (σ := δ) → CallsAt bald_par.Par I E A),
    DriverWriterAbsent.Direct (invoke p s y serial par calls) (BaldStage.bytesOf bytes)

/-- For each branch of the frame preparation, exhibit one layout for
all candidate iterators, scheduling choices and callback results. -/
theorem original {s : BaldStage.Sections} (site : Site p jobs flags files out ps s order ys x)
    (sameRows : Coordinates s out ps)
    (o : DriverNoIPLT.Origins (τ := τ)) (a : DriverWriterAbsent.Options α)
    (e : Environment ρ υ) (aligned : Aligned e p) (links : Links ρ) (bytes : Slice Std.U8) :
    e.objects.val.map (·.data) = e.inputs.val.map (·.data) ∧
    bald_eh_frame.input_sections (σ := ρ) e.par (table ps) = ok (.new _) ∧
    ∃ eh, collected e ps eh ∧ EmptyCollection eh ∧
      ∀ collect wide, ∃ ids y,
        attach p out (prepareFrame collect wide eh) = ok (ids,out,prepareFrame collect wide eh) ∧
        (∀ candidates, deliver x ps candidates ids = some (put x ids)) ∧
        Reached p jobs flags files o out a (put x ids) y ∧
        y.sections = x.sections ∧ idsOf y = ids ∧ ids = (none,none) ∧
        borrowed e.layout y = some (W.withIds e.layout ids) ∧
        write e (image bytes) (idsOf y) = ok (.Ok (),image bytes) ∧
        Views jobs ps y ∧ Shortcut p s y e.par bytes := by
  obtain ⟨scan,eh,run,empty,next⟩ := returns p site.fill e links (image bytes)
  refine ⟨aligned.1.trans aligned.2.symm,scan,eh,run,empty,?_⟩
  intro collect wide
  obtain ⟨ids,called,none_,noop⟩ := next collect wide
  obtain ⟨y,go,three,read,sections⟩ := (forward site [] o a ids).2
  refine ⟨ids,y,called,fun js => (forward site js o a ids).1,go,sections,read,none_,
    by rw [borrowed_eq,read],by rw [read,noop],?_,?_⟩
  · unfold Views
    rw [sections]
    exact sharedRows site sameRows
  have same := congrArg Prod.fst read
  refine ⟨three.absent none_ same,?_⟩
  intro I E A serial calls
  exact (DriverWriterAbsent.write_sections (updated site ids) go none_ same serial e.par
    calls (BaldStage.bytesOf bytes)).2

#print axioms original
end LinkReference.Equivalence.DriverWriterFrameJoin
