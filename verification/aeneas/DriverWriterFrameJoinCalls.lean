import DriverWriterFrameJoinPacked
import DriverProductionFramesWriter

/-! Project the two inputs to the collector and frame writer by occurrence.
Their unused parsed fields and foreign resolutions remain abstract. Use
the very same OutSecs for the opaque unwind argument. Neither an empty
output nor the initial contents of the writer's section-ID field are
required. -/
open Aeneas Aeneas.Std Result DriverProductionFramesCollect
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
namespace LinkReference.Equivalence.DriverWriterFrameJoin
open DriverWriterAbsent
namespace W
export DriverProductionFramesWriter (Frames skipped Transfer withIds)
end W

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Specialize the opaque inputs of layout-unwind to the returned GNU
bin and original binding. Any foreign functions that would allocate
sections fail here, so they cannot be used to prove the shortcut. -/
inductive Unwind (σ : Type) | mk

instance {σ : Type} [bald_reloc_scan_x86_64.Foreign σ] :
    bald_layout_unwind.Foreign (Unwind σ) := ⟨OutSecs,BaldStage.Binding σ⟩

instance {σ : Type} [bald_reloc_scan_x86_64.Foreign σ] :
    bald_layout_unwind.Calls (Unwind σ) where
  function0 _ x := ok x
  function1 _ _ _ _ := fail .panic
  function2 _ _ := fail .panic
  function3 _ := fail .panic

variable {σ ρ υ : Type} [bald_reloc_scan_x86_64.Foreign σ]
  [bald_eh_frame.Foreign ρ] [bald_eh_frame.Calls ρ]
  [bald_output_apply_eh.Foreign υ] [bald_output_apply_eh.Calls υ]

abbrev Object (ρ : Type) [bald_eh_frame.Foreign ρ] :=
  bald_eh_frame.bald_input_types.ObjectFile (σ := ρ)

abbrev Input (υ : Type) [bald_output_apply_eh.Foreign υ] :=
  bald_output_apply_eh.bald_input_types.ObjectFile (σ := υ)

structure Environment (ρ υ : Type) [bald_eh_frame.Foreign ρ] [bald_output_apply_eh.Foreign υ] where
  par : bald_par.Par
  diag : bald_eh_frame.bald_args_diagnostics.Diagnostics (σ := ρ)
  objects : Slice (Object ρ)
  binding : bald_eh_frame.bald_resolve_types.Resolution (σ := ρ)
  cache : bald_output_apply_eh.bald_input_cache_state.CacheRecorder (σ := υ)
  preserve : Bool
  inputs : Slice (Input υ)
  layout : DriverProductionFramesWriter.Layout υ

def Aligned (e : Environment ρ υ) (p : BaldStage.Program σ) : Prop :=
  e.objects.val.map (·.data) = p.files.map (·.file.data) ∧
  e.inputs.val.map (·.data) = p.files.map (·.file.data)

def attach (p : BaldStage.Program σ) (out : OutSecs) (eh : W.Frames) :=
  bald_layout_unwind.attach_eh_frame (σ := Unwind σ) out eh false false p.binding none

def write (e : Environment ρ υ) (image : FrameSections.Image) (ids : Ids) :=
  bald_output_apply_eh.write_eh_frame e.par e.cache e.preserve image e.inputs (W.withIds e.layout ids)

/-- Reborrow the collector's size, count and empty fragments when it
ran. With no PLT generation, the other case is the default with the
wide hint. Attachment with header disabled and no recount observes
only size. The unused record fields are not a serialization claim. -/
abbrev Collected (ρ : Type) [bald_eh_frame.Foreign ρ] :=
  bald_eh_frame.bald_layout_script_types.EhFrames (σ := ρ)

def prepareFrame (collect wide : Bool) (eh : Collected ρ) : W.Frames :=
  if collect then {W.skipped wide with size := eh.size, fde_count := eh.fde_count}
  else W.skipped wide

omit [bald_eh_frame.Calls ρ] in
theorem prepared (collect wide : Bool) {eh : Collected ρ} (empty : EmptyCollection eh) :
    (∃ w, prepareFrame collect wide eh = W.skipped w) ∨ W.Transfer eh (prepareFrame collect wide eh) := by
  cases collect
  · exact .inl ⟨wide,rfl⟩
  · exact .inr ⟨rfl,by rw [empty.1]; rfl,rfl⟩

def collected (e : Environment ρ υ) (ps : DriverWriterAbsent.Places) (eh : Collected ρ) :=
  bald_eh_frame.collect_with_policy (σ := ρ) e.par e.diag e.objects e.binding (table ps)
    ⟨false,false,false,false⟩ = ok (.Ok eh)

theorem returns (p : BaldStage.Program σ) {out ps} (run : classified out ps)
    (e : Environment ρ υ) (links : Links ρ) (image : FrameSections.Image) :
    bald_eh_frame.input_sections (σ := ρ) e.par (table ps) = ok (.new _) ∧
    ∃ eh, collected e ps eh ∧ EmptyCollection eh ∧
      ∀ collect wide, ∃ ids,
        attach p out (prepareFrame collect wide eh) = ok (ids,out,prepareFrame collect wide eh) ∧
        ids = (none,none) ∧ write e image ids = ok (.Ok (),image) := by
  obtain ⟨scan,eh,ran,empty,next⟩ := DriverProductionFramesWriter.direct
    (σ := Unwind σ) selected directFiles (binned run) links e.par e.diag e.objects e.binding
    out p.binding e.cache e.preserve image e.inputs e.layout
  exact ⟨scan,eh,ran,empty,fun c w => next _ (prepared c w empty)⟩

#print axioms prepared
#print axioms returns
end LinkReference.Equivalence.DriverWriterFrameJoin
