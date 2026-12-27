import DriverWriterFrameJoinCalls
import DriverWriterFrameJoinTail

/-! The early-continue case of referenced applies to *every* iterator of
candidate section numbers, including out-of-bounds numbers. Only after
checking the actual placement words do we forward the attachment IDs.
The surrounding layout can initially contain any frame and header. -/
open Aeneas Aeneas.Std Result LoadStage HeaderHandover
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
namespace LinkReference.Equivalence.DriverWriterFrameJoin
open DriverWriterAbsent DriverProductionSlots
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def refs (ps : DriverWriterAbsent.Places) (candidates : List (List Nat)) :=
  Flow.referenced bald_eh_frame.bald_layout_placement.EH_FRAME_SEC candidates
    ((table ps).val.map fun vs => vs.val.map (·.out_sec))

theorem unreferenced {out ps} (run : classified out ps) (candidates : List (List Nat)) :
    refs ps candidates = some false := by
  apply Flow.miss
  intro row m word w
  obtain ⟨vs,atFile,rfl⟩ := List.mem_map.mp m
  obtain ⟨v,atRow,rfl⟩ := List.mem_map.mp w
  obtain ⟨f,hf⟩ := List.mem_iff_getElem?.mp atFile
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp atRow
  obtain ⟨r,h,word,_⟩ := borrow out hf hi
  have ne := DriverProductionFrames.ordinary
    (DriverProductionFrames.sources selected directFiles).1 ((binned run).route f i r h)
  intro eq
  apply ne
  rw [word,eq]
  kernel_rfl

variable {σ τ δ α : Type} [bald_reloc_scan_x86_64.Foreign σ] [bald_reloc_scan_x86_64.Calls σ]
  [bald_layout_ifunc_aliases.Foreign τ] [bald_output_header_layout.Foreign δ]
  {p : BaldStage.Program σ} {jobs : Jobs σ} {flags : Slice Std.U8}
  {files : DriverNoIPLT.Files (τ := τ)} {o : DriverNoIPLT.Origins (τ := τ)}
  {out : OutSecs} {ps : DriverWriterAbsent.Places} {s : BaldStage.Sections}
  {order : Slice LoadBody.Id} {ys : Slice Step.Section} {x y : Layout (σ := δ)} {a : Options α}

def idsOf (x : Layout (σ := δ)) : Ids := (x.synthetic.eh_sec,x.synthetic.eh_hdr_sec)

def put (x : Layout (σ := δ)) (ids : Ids) : Layout (σ := δ) :=
  { x with synthetic := { x.synthetic with eh_sec := ids.1, eh_hdr_sec := ids.2 } }

def deliver (x : Layout (σ := δ)) (ps : DriverWriterAbsent.Places) (candidates : List (List Nat)) (ids : Ids) :=
  (through ids (refs ps candidates)).map (put x)

theorem preserved (go : Reached p jobs flags files o out a x y) : idsOf y = idsOf x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,dyn,_,last⟩ := go
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp dyn
  unfold DriverWriterAbsent.prepare DriverNoInterpreter.prepare at last
  obtain ⟨_,_,last⟩ := FrameSections.unbind last
  obtain ⟨_,_,last⟩ := FrameSections.unbind last
  obtain ⟨_,_,last⟩ := FrameSections.unbind last
  obtain ⟨_,_,last⟩ := FrameSections.unbind last
  cases ParseRun.same last
  rfl

theorem updated (site : Site p jobs flags files out ps s order ys x) (ids : Ids) :
    Site p jobs flags files out ps s order ys (put x ids) := by
  cases site
  constructor <;> assumption

theorem forward (site : Site p jobs flags files out ps s order ys x) (candidates : List (List Nat))
    (o : DriverNoIPLT.Origins (τ := τ)) (a : Options α) (ids : Ids) :
    deliver x ps candidates ids = some (put x ids) ∧
    ∃ y, Reached p jobs flags files o out a (put x ids) y ∧
      Three y ∧ idsOf y = ids ∧ y.sections = x.sections := by
  constructor
  · unfold deliver
    rw [unreferenced site.fill]
    rcases ids with ⟨_|i,h⟩
    · have eq : through (none,h) (some false) = some (none,h) := by
        unfold through
        rw [sites.1,sites.2.1,sites.2.2]
        exact copied _
      rw [eq]; rfl
    · rw [presentPath]; rfl
  · obtain ⟨y,go,three,sections,_⟩ := production (updated site ids) o a
    exact ⟨y,go,three,preserved go,sections⟩

#print axioms unreferenced
#print axioms preserved
#print axioms updated
#print axioms forward
end LinkReference.Equivalence.DriverWriterFrameJoin
