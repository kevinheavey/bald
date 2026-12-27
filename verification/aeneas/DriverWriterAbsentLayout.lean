import DriverWriterAbsentScan
import DriverNoInterpreterControls
import DriverGnuDomainExamples
import DriverWriterShortcut

/-! The section-vector index and address order are different. The
serial bin supplies the former (including zero-sized sections). Address
assignment may update the vector but must preserve its names by index.
The address order is copied separately and never used for name lookup.
The ambient layout supplies all fields outside the observed stores. -/
open Aeneas Aeneas.Std Result LoadStage HeaderHandover
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
namespace LinkReference.Equivalence.DriverWriterAbsent
open DriverProductionSlots DriverPositiveExample
open DriverRouteEvidence.Witness (args)
open bald_reloc_scan_x86_64.bald_layout_placement (ScanTargets)
open DriverProductionObserve.WriterShortcut
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

abbrev Places := List (Std.U32 × Std.U64)

def classified (out : OutSecs) (ps : Places) :=
  StoreLink.Filled StoreGnu.gnu (StoreLink.Serial false)
    DriverNoInterpreter.Pair.first DriverNoInterpreter.Pair.rows ps out

theorem bins {out ps} (run : classified out ps) : DriverNoInterpreter.Bins out :=
  ⟨DriverNoInterpreter.Pair.first,DriverNoInterpreter.Pair.rows,ps,
   ⟨rfl,rfl,rfl⟩,by decide,DriverNoInterpreter.Pair.named,run⟩

/-- Transfer all four fields of OutSecs into configure_ifunc_sections.
In particular by_name is not reconstructed from the section list. -/
def forIPLT (out : OutSecs) : DriverNoIPLT.Out :=
  ⟨out.append_descriptions,copyVec (fun s =>
    ⟨s.name,s.flags,s.sh_type,s.script_command,s.align,s.size,s.entsize,s.addr,s.lma,s.offset,
     s.rank,s.mbind_node,s.inputs,s.script_name_primary,s.backend_metadata,s.script_input_policy⟩)
    out.secs,out.by_name,out.by_command⟩

def rows (out : OutSecs) := over DriverNoInterpreter.step out.secs.slice

theorem byIndex (out : OutSecs) :
    (forIPLT out).secs.val.map (·.name) = (rows out).val.map (·.name) ∧
    (forIPLT out).secs.val.map (·.flags) = out.secs.val.map (·.flags) ∧
    (forIPLT out).by_name = out.by_name := by
  simp [forIPLT,copyVec,rows,over,DriverNoInterpreter.step,slice_val,Function.comp_def]

variable {σ τ δ : Type} [bald_reloc_scan_x86_64.Foreign σ] [bald_reloc_scan_x86_64.Calls σ]
  [bald_layout_ifunc_aliases.Foreign τ] [bald_output_header_layout.Foreign δ]

/-- Remaining caller and foreign contracts. The six classified
placements are indexed by the reference (file, section), independent of
the order in which addresses are assigned. ScanTargets reads only the
target, never the concurrently computed offset. Supplying Scheduled
includes ordinary file features and the per-row reader contracts. -/
structure Site (p : BaldStage.Program σ) (jobs : Jobs σ) (flags : Slice Std.U8)
    (files : DriverNoIPLT.Files (τ := τ)) (out : OutSecs) (ps : Places)
    (stage : BaldStage.Sections) (order : Slice LoadBody.Id) (ys : Slice Step.Section)
    (x : Layout (σ := δ)) : Prop where
  command : p.settings.words = args
  chosen : p.files.map (fun u => BaldStage.bytesOf u.file.data) =
    PC.program.link.source.files.toList.map (·.bytes)
  same : files.val.map (fun f => BaldStage.bytesOf f.data) =
    p.files.map (fun u => BaldStage.bytesOf u.file.data)
  fill : classified out ps
  placed : List.Forall₂ (fun a v =>
    stage.placements a.file a.data.index = some ⟨~~~v.1,v.2⟩) PC.program.atoms.toList ps
  outputs : stage.outputs = (rows out).val.map staged
  schedule : Scheduled p jobs flags false
  -- OutputHeaderLayout leaves PlacementTarget opaque (Foreign.type18).
  -- It must stand for the original word, not just an output index.
  layoutViews : ∃ word : Std.U32 = bald_output_header_layout.bald_layout_placement.PlacementTarget (σ := δ),
    ∀ i < p.files.length, ∀ j : Nat,
    ((x.sections.placements.val[i]?).bind fun v => v.val[j]?).map (fun row => (row.out_sec,row.offset)) =
      (stage.placements i j).map (fun row => (cast word row.out_sec,row.offset))
  -- No subsequent reclassification on this route. Flag construction,
  -- finalization and delivery are outside the three guard callees.
  saved : x.relocations.global_flags.val = flags.val
  sectionFlags : ∀ i < p.files.length,
    (jobs i).common.section_flags.val = out.secs.val.map (·.flags)
  views : ∀ i < p.files.length, ∀ j : Std.Usize,
    ScanTargets.get (jobs i).places j = ok ((stage.placements i j.val).map (·.out_sec))
  complete : ∀ i < p.files.length, ∀ r, ScanTargets.indices (jobs i).places = ok r →
    r.start.val = 0 ∧ r.end.val = (jobs i).obj.sections.val.length
  assigned : DriverNoInterpreter.Preserved out ys
  sections : x.sections.outsecs.val = ys.val.map DriverAddressPass.output
  ordered : ∃ ss, LoadBody.Ordered ys order ss
  addressOrder : x.sections.order.val = order.val
  gnu : x.target.lld = false
  machine : x.target.arch = .X86_64
  executable : x.dynamic.shared = false

/-- Retain the unknown payload on the present branch. An unobserved
path (outer none) is never interpreted as missing metadata. -/
def restore (payload : Option α) : Option (Option Unit) → Option (Option α)
  | none => none
  | some none => some none
  | some (some ()) => payload.map some

theorem erased {payload : Option α} {tag v} (h : restore payload tag = some v) :
    tag = some (v.map fun _ => ()) := by
  rcases tag with _ | (_ | ⟨⟩) <;> cases payload <;> simp [restore] at h <;> subst v <;> rfl

def dynamic (x : Layout (σ := δ)) (tag : Option (Option Unit)) : Option (Layout (σ := δ)) :=
  (restore x.dynamic.info tag).map fun d => {x with dynamic := {x.dynamic with info := d}}

theorem exactTag {x y : Layout (σ := δ)} {tag} (copy : dynamic x tag = some y) :
    tag = some (y.dynamic.info.map fun _ => ()) := by
  obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp copy
  exact erased h

/-- The four operands of the MIR closure, all from a single Layout. -/
def fields (x : Layout (σ := δ)) :=
  Fields.mk x.dynamic.info x.synthetic.ifunc_sections x.synthetic.interp_phdr x.synthetic.eh_sec

/-- The Charon guard and the rustc closure read the same discriminants
also on the rejected arms, with no equality on the boxed payload. -/
theorem agreement (x : Layout (σ := δ)) :
    DriverNoDynamicInfo.dynamicGuard (some (x.dynamic.info.map fun _ => ()))
      x.synthetic.ifunc_sections.isSome x.synthetic.interp_phdr.isSome =
    some ((fields x).info.isSome || (fields x).ifunc_sections.isSome || (fields x).interp_phdr.isSome) := by
  unfold DriverNoDynamicInfo.dynamicGuard
  simp only [DriverNoDynamicInfo.writer,fields]
  cases x.dynamic.info <;> rfl

structure Three (x : Layout (σ := δ)) : Prop where
  info : x.dynamic.info = none
  ifunc : x.synthetic.ifunc_sections = none
  interp : x.synthetic.interp_phdr = none

/-- Same pair as DriverProductionFramesWriter.direct. It is necessary
that the first id reaches this very layout, including any later edits. -/
abbrev Ids := Option Std.U32 × Option Std.U32

theorem Three.absent {x : Layout (σ := δ)} (h : Three x) {ids : Ids}
    (attached : ids = (none,none)) (copy : x.synthetic.eh_sec = ids.1) :
    Absent (fields x) :=
  ⟨h.info,h.ifunc,h.interp,copy.trans (congrArg Prod.fst attached)⟩

#print axioms bins
#print axioms byIndex
#print axioms erased
#print axioms exactTag
#print axioms agreement
#print axioms Three.absent
end LinkReference.Equivalence.DriverWriterAbsent
