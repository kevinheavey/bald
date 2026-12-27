import DriverWriterAbsentControls
import DriverProductionFramesPacked

/-! The two scanner views and the frame iterator see the same words.
The six placements come from the serial GNU fill. All other input slots
in this projection are dropped. No claim about dispatch to a particular
binner loop. -/
open Aeneas Aeneas.Std Result LoadStage HeaderHandover
open DriverProductionFrames DriverProductionFramesCollect
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
namespace LinkReference.Equivalence.DriverWriterFrameJoin
open DriverWriterAbsent DriverPositiveExample DriverProductionSlots
open DriverWriterAbsent.Sample (place extent stage)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem directFiles : DirectFiles PC.files PC.program.link.source := by
  have pair : PC.program.link.source.files.toList.map (fun f => (f.path,f.bytes)) =
      [("a.o",PC.first),("b.o",LinkShared.second)] := by
    rw [← PC.one_is,← LinkShared.Run.two_is]
    kernel_rfl
  intro f mem
  have h := List.mem_map_of_mem (f := fun f : SystemLink.ObjectFile => (f.path,f.bytes))
    (show f ∈ PC.program.link.source.files.toList by simpa using mem)
  rw [pair] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨p,b⟩ | ⟨p,b⟩ <;> rw [p,b]
  · exact ⟨⟨by decide +kernel,by decide +kernel,rfl,_,rfl,DriverGnuDomain.caller⟩,rfl⟩
  · exact ⟨⟨by decide +kernel,by decide +kernel,rfl,_,rfl,DriverGnuDomain.callee⟩,rfl⟩

abbrev Placement := bald_eh_frame.bald_layout_placement.Placement

def file (ps : DriverWriterAbsent.Places) (f : Nat) : Slice Placement :=
  .from ((List.range (extent f).val).map fun i =>
    ⟨(place ps f i).out_sec,(place ps f i).offset⟩)
    (by rw [List.length_map,List.length_range]; scalar_tac)

def table (ps : DriverWriterAbsent.Places) : Rows := .from [file ps 0,file ps 1] (by scalar_tac)

theorem get {ps f vs} (h : (table ps).val[f]? = some vs) :
    f < 2 ∧ vs = file ps f := by
  have lt : f < 2 := (List.getElem?_eq_some_iff.mp h).1
  refine ⟨lt,?_⟩
  rcases Sample.two lt with rfl | rfl <;> exact (Option.some.inj h).symm

theorem coords (ps : DriverWriterAbsent.Places) (out : OutSecs) (f i : Nat) :
    ((file ps f).val[i]?).map (fun v => (v.out_sec,v.offset)) =
      ((stage out ps).placements f i).map (fun v => (v.out_sec,v.offset)) := by
  by_cases h : i < (extent f).val <;> simp [file,stage,h]

theorem borrow {ps : DriverWriterAbsent.Places} (out : OutSecs) {f vs i v}
    (h : (table ps).val[f]? = some vs) (hit : vs.val[i]? = some v) :
    ∃ row, (stage out ps).placements f i = some row ∧ row.out_sec = v.out_sec ∧ row.offset = v.offset := by
  obtain ⟨_,rfl⟩ := get h
  have eq := (coords ps out f i).symm
  rw [hit] at eq
  obtain ⟨row,at_,same⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨row,at_,Prod.mk.inj same⟩

theorem bounds (ps : DriverWriterAbsent.Places) :
    (table ps).val.length ≤ 2^32 ∧ ∀ vs ∈ (table ps).val, vs.val.length ≤ 2^32 := by
  refine ⟨by change 2 ≤ _; decide,?_⟩
  intro vs mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨lt,rfl⟩ := get hit
  rw [file,Slice.from_val,List.length_map,List.length_range]
  rcases Sample.two lt with rfl | rfl <;> decide

variable {σ τ δ : Type} [bald_reloc_scan_x86_64.Foreign σ] [bald_reloc_scan_x86_64.Calls σ]
  [bald_layout_ifunc_aliases.Foreign τ] [bald_output_header_layout.Foreign δ]
  {p : BaldStage.Program σ} {jobs : Jobs σ} {flags : Slice Std.U8}
  {files : DriverNoIPLT.Files (τ := τ)} {out : OutSecs} {ps : DriverWriterAbsent.Places}
  {order : Slice LoadBody.Id} {ys : Slice Step.Section} {x : Layout (σ := δ)}

def Views (jobs : Jobs σ) (ps : DriverWriterAbsent.Places) (x : Layout (σ := δ)) : Prop :=
    ∃ word : Std.U32 = bald_output_header_layout.bald_layout_placement.PlacementTarget (σ := δ),
    ∀ f vs, (table ps).val[f]? = some vs →
      ∀ i : Std.Usize,
        bald_reloc_scan_x86_64.bald_layout_placement.ScanTargets.get (jobs f).places i =
          ok ((vs.val[i.val]?).map (·.out_sec)) ∧
        ((x.sections.placements.val[f]?).bind fun v => v.val[i.val]?).map (fun v => (v.out_sec,v.offset)) =
          (vs.val[i.val]?).map (fun v => (cast word v.out_sec,v.offset))

/-- Only the placements of the two actual files are fixed. The frame
list and the other stage fields are not read by the frame scanner. -/
def Coordinates (s : BaldStage.Sections) (out : OutSecs) (ps : DriverWriterAbsent.Places) :=
  ∀ f < 2, ∀ i, s.placements f i = (stage out ps).placements f i

theorem sharedRows {s : BaldStage.Sections} (site : Site p jobs flags files out ps s order ys x)
    (same : Coordinates s out ps) : Views jobs ps x := by
  obtain ⟨word,views⟩ := site.layoutViews
  refine ⟨word,?_⟩
  intro f vs hit i
  obtain ⟨lt,rfl⟩ := get hit
  have hi : f < p.files.length := by rw [DriverWriterAbsent.length site]; exact lt
  rw [site.views f hi,views f hi,same f lt]
  have eq := coords ps out f i.val
  exact ⟨congrArg ok (by simpa [Function.comp_def] using (congrArg (Option.map Prod.fst) eq.symm)),
    by simpa [Function.comp_def] using (congrArg (Option.map fun v => (cast word v.1,v.2)) eq.symm)⟩

#print axioms directFiles
#print axioms borrow
#print axioms bounds
#print axioms sharedRows
end LinkReference.Equivalence.DriverWriterFrameJoin
