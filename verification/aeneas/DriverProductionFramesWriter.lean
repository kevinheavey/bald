import DriverProductionFrames
import FrameBare
import FrameAttach

/-! Layout and writing, without PLT generation. The default record of
layout-settle::scans::collect and EhLayout::new are outside these roots.
Use their fields explicitly. A requested, named empty index is a different
path, even on GNU x86. -/
open Aeneas Aeneas.Std Result
namespace DriverProductionFramesWriter
open bald_layout_unwind

abbrev Frames := bald_layout_script_types.EhFrames
abbrev Ids := Option Std.U32 × Option Std.U32

/-- The derived Rust default, with the wide-header hint applied. -/
def skipped (wide : Bool) : Frames :=
  ⟨0#u32,0#u8,.new _,0#u64,0#usize,0#u64,.new _,wide,.All,none,none,.None,false,false⟩

variable {ρ : Type} [bald_eh_frame.Foreign ρ]

/-- Projection between the two extractions, for the fields observed
before returning from attachment. No PLT plan was added in between. -/
structure Transfer (from_ : bald_eh_frame.bald_layout_script_types.EhFrames (σ := ρ)) (to_ : Frames) : Prop where
  size : to_.size = from_.size
  fragments : to_.frags.val.length = from_.frags.val.length
  generation : to_.generated = none

def Vacant (eh : Frames) : Prop :=
  eh.size = 0#u64 ∧ eh.frags.val = [] ∧ eh.generated = none

theorem default_vacant (wide : Bool) : Vacant (skipped wide) := by
  simp [Vacant,skipped]

theorem transferred {from_ to_} (empty : DriverProductionFramesCollect.EmptyCollection from_)
    (same : Transfer from_ to_) : Vacant to_ := by
  refine ⟨same.size.trans (UScalar.eq_of_val_eq (by simpa using empty.2.1)),
    List.length_eq_zero_iff.mp ?_,same.generation⟩
  rw [same.fragments,empty.1]; rfl

variable {σ : Type} [bald_layout_unwind.Foreign σ] [bald_layout_unwind.Calls σ]

/-- The layout catalog leaves the Arc dereference foreign. -/
def Deref (σ : Type) [Foreign σ] [Calls σ] (eh : Frames) : Prop :=
  alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref (σ := σ) alloc.alloc.Global eh.frags = ok eh.frags

/-- With no pending recount, GNU returns before allocating either
section. With the header disabled no symbol lookup is required. -/
theorem attach (out : bald_layout_script_types.OutSecs (σ := σ)) (eh : Frames)
    (hdr : Bool) (resolution : bald_resolve_types.Resolution (σ := σ)) (vacant : Vacant eh)
    (arc : hdr = true → Deref σ eh) (unnamed : hdr = true → names_table (σ := σ) resolution = ok false) :
    attach_eh_frame (σ := σ) out eh hdr false resolution none = ok ((none,none),out,eh) := by
  obtain ⟨size,_,_⟩ := vacant
  unfold Deref at arc
  cases hdr with
  | false => simp [attach_eh_frame,settle,size]
  | true =>
    simp [attach_eh_frame,settle,size,arc rfl,alloc.vec.Vec.is_empty,
      core.option.Option.is_none,unnamed rfl]

/-- Preserve a failing lookup when the empty-header branch needs it. -/
theorem lookup_error (out : bald_layout_script_types.OutSecs (σ := σ)) (eh : Frames)
    (resolution : bald_resolve_types.Resolution (σ := σ)) (vacant : Vacant eh) {e}
    (arc : Deref σ eh) (failed : names_table (σ := σ) resolution = fail e) :
    attach_eh_frame (σ := σ) out eh true false resolution none = fail e := by
  obtain ⟨_,frags,generated⟩ := vacant
  unfold Deref at arc
  simp [attach_eh_frame,settle,arc,alloc.vec.Vec.is_empty,frags,generated,
    core.option.Option.is_none,failed]

section
open bald_output_apply_eh
variable {τ : Type} [bald_output_apply_eh.Foreign τ] [bald_output_apply_eh.Calls τ]

abbrev Layout (τ : Type) [bald_output_apply_eh.Foreign τ] :=
  bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := τ)

/-- The sections field of EhLayout::new, for the synthetic IDs returned
by attachment. This assumes no later insertion (in particular by
layout-unwind::referenced). Other fields are arbitrary. -/
def withIds (layout : Layout τ) (ids : Ids) : Layout τ :=
  { layout with sections := ids.1.map fun frame => { frame, header := ids.2 } }

theorem write (out : bald_layout_unwind.bald_layout_script_types.OutSecs (σ := σ)) (eh : Frames)
    (hdr : Bool) (resolution : bald_layout_unwind.bald_resolve_types.Resolution (σ := σ))
    (vacant : Vacant eh) (arc : hdr = true → Deref σ eh) (unnamed : hdr = true → names_table (σ := σ) resolution = ok false)
    (par : bald_par.Par) (cache : bald_input_cache_state.CacheRecorder (σ := τ))
    (preserve : Bool) (image : FrameSections.Image)
    (files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := τ))) (layout : Layout τ) :
    ∃ ids, attach_eh_frame (σ := σ) out eh hdr false resolution none = ok (ids,out,eh) ∧
      ids = (none,none) ∧
      write_eh_frame par cache preserve image files (withIds layout ids) = ok (.Ok (),image) := by
  exact ⟨_,attach out eh hdr resolution vacant arc unnamed,rfl,FrameBare.unchanged (.inl rfl)⟩

open DriverProductionFrames DriverProductionFramesCollect
open LinkReference.Equivalence

/-- Direct GNU inputs through the reached calls, with no header request
or pending recount. The conclusion covers both ways of preparing the
layout. The empty scan and hypothetical collection do not require that
the fast path actually called the collector. -/
theorem direct [bald_eh_frame.Calls ρ] {disk args p s rows}
    (ask : AsksSystemFor DriverGnuDomain.inv disk args p)
    (files : DirectFiles disk p.link.source) (bin : Binned p.link.source s rows)
    (links : Links ρ) (par : bald_par.Par)
    (diag : bald_eh_frame.bald_args_diagnostics.Diagnostics (σ := ρ))
    (objects : Slice (bald_eh_frame.bald_input_types.ObjectFile (σ := ρ)))
    (binding : bald_eh_frame.bald_resolve_types.Resolution (σ := ρ))
    (out : bald_layout_unwind.bald_layout_script_types.OutSecs (σ := σ))
    (resolution : bald_layout_unwind.bald_resolve_types.Resolution (σ := σ))
    (cache : bald_input_cache_state.CacheRecorder (σ := τ)) (preserve : Bool)
    (image : FrameSections.Image)
    (inputs : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := τ))) (layout : Layout τ) :
    bald_eh_frame.input_sections (σ := ρ) par rows = ok (.new _) ∧
    ∃ collected, bald_eh_frame.collect_with_policy (σ := ρ) par diag objects binding rows
        ⟨false,false,false,false⟩ = ok (.Ok collected) ∧ EmptyCollection collected ∧
      ∀ eh, (∃ wide, eh = skipped wide) ∨ Transfer collected eh →
        ∃ ids, attach_eh_frame (σ := σ) out eh false false resolution none = ok (ids,out,eh) ∧
          ids = (none,none) ∧
          write_eh_frame par cache preserve image inputs (withIds layout ids) = ok (.Ok (),image) := by
  obtain ⟨scan,eh,run,empty⟩ := DriverProductionFrames.collect ask files bin links par diag objects
    binding ⟨false,false,false,false⟩
  refine ⟨scan,eh,run,empty,fun prepared how => ?_⟩
  have vacant : Vacant prepared := by
    rcases how with ⟨wide,rfl⟩ | same
    · exact default_vacant wide
    · exact transferred empty same
  exact write out prepared false resolution vacant (by simp) (by simp) par cache preserve image inputs layout

#print axioms direct
/-- Lift the no-op to stage 88, using the existing representation of
a call on a whole file. The writer layout takes its section IDs from
the actual attachment result. -/
theorem rewrite {υ : Type} [SharedTypes.Foreign υ] {s : BaldStage.Stages υ}
    {p : BaldStage.Program υ} {o : BaldStage.Sections} {a : BaldStage.Addresses}
    {out : bald_layout_unwind.bald_layout_script_types.OutSecs (σ := σ)} {eh : Frames}
    {hdr : Bool} {resolution : bald_layout_unwind.bald_resolve_types.Resolution (σ := σ)}
    (vacant : Vacant eh) (arc : hdr = true → Deref σ eh)
    (unnamed : hdr = true → names_table (σ := σ) resolution = ok false)
    {ids out' eh'} (attached : attach_eh_frame (σ := σ) out eh hdr false resolution none = ok (ids,out',eh'))
    {par cache preserve files} {layout : Layout τ}
    (calls : FrameShipped.Calls_ s p o a par cache preserve files (withIds layout ids))
    (old : ByteArray) (big : a.finish ≤ old.size) (fits : old.size ≤ Std.Usize.max) :
    s.rewrite p o a old = some old := by
  cases ParseRun.same (attached.symm.trans (attach out eh hdr resolution vacant arc unnamed))
  obtain ⟨image,before,forward,back⟩ := calls.each_ old big fits
  have run : write_eh_frame par cache preserve image files (withIds layout (none,none)) = ok (.Ok (),image) :=
    FrameBare.unchanged (.inl rfl)
  obtain ⟨new,ran⟩ := Option.isSome_iff_exists.mp (back ⟨image,run⟩)
  obtain ⟨result,made,after⟩ := forward new ran
  obtain rfl : image = result := by simpa using run.symm.trans made
  have same : new = old := ByteArray.ext (Array.ext_getElem? fun _ =>
    after.same before (after.1.trans before.1.symm) rfl)
  rwa [same] at ran

#print axioms rewrite
#print axioms write
end
#print axioms default_vacant
#print axioms transferred
#print axioms attach
#print axioms lookup_error
end DriverProductionFramesWriter
