import DriverProductionFrames
import PlacedClasses

/-! From the decisions of the parallel binner to the rows read by
the collector. Packed tag 2 is EhFrame, whereas placement target 2
is Merge. These are different encodings. -/
open Aeneas Aeneas.Std Result SystemLink
open bald_layout_bin_serial
open bald_layout_bin_serial.bald_layout_bin_chunks (PackedClass SecClass FileMergeId)
open bald_layout_merge_types (OutputSectionId MergeMapId)
open DriverProductionFrames

namespace DriverProductionFramesPacked

/-- Which parallel decision got packed. The last case is the spelling
branch of bald-layout-bin-classify after the earlier exits. -/
inductive Decision (r : Resolved) (f i : Nat) : SecClass → Prop
  | dropped : Decision r f i .Dropped
  | merge (id) : Decision r f i (.Merge id)
  | property : Decision r f i .Property
  | attributes : Decision r f i .RiscvAttrs
  | normal (chunk rel) : Decision r f i (.Normal chunk rel)
  | named (n : Slice Std.U8) (frame : Bool) (chunk rel) :
      Live.Place r f i → (Live.at' r f i).alloc = true → r.dropped[f]!.contains i = false →
      n.val.map UScalar.val = CoreLink.letters (Live.at' r f i).name →
      bald_input_parse.bald_section_class.is_eh_frame n false = ok frame →
      Decision r f i (if frame then .EhFrame else .Normal chunk rel)

variable {M : Type} {merges : core.ops.function.Fn M FileMergeId MergeMapId}
  {merge : M} {starts : Slice (OutputSectionId × Std.U64)} {r : Resolved} {f i : Nat}

def stage (c : PackedClass) : bald_output_apply_types.bald_layout_placement.Placement :=
  ⟨(PlacedClasses.read c).out_sec,(PlacedClasses.read c).offset⟩

private theorem normal {new : PackedClass} {chunk rel}
    (fits : ∀ x ∈ starts.val, x.1.val < 2^32 - 3)
    (row : PlacedClasses.RowOf merges merge starts (PlacedClasses.read new) (.Normal chunk rel)) :
    Route r f i (stage new) := by
  obtain ⟨id,start,here,target,_⟩ := row
  have small := fits (id,start) (List.mem_of_getElem? here)
  change id.val < _ at small
  obtain ⟨out,run,eq⟩ := bald_output_apply_types.output_exact (stage new).out_sec
  have placed : out = some id := (eq id).mpr ⟨by change 2 < (PlacedClasses.read new).out_sec.val; omega,
    by rw [Nat.add_comm]; exact target⟩
  exact .output (placed ▸ run)

theorem place {old : PackedClass} {c : SecClass} (decided : Decision r f i c)
    (packed : old.get = ok c) (fit : PlacedClasses.Fit merges merge starts c)
    (fits : ∀ x ∈ starts.val, x.1.val < 2^32 - 3) :
    ∃ new, runs.place_class merges old starts merge = ok new ∧ Route r f i (stage new) := by
  obtain ⟨new,run,row⟩ := PlacedClasses.class_placed packed fit
  refine ⟨new,run,?_⟩
  cases decided with
  | dropped | property | attributes =>
    apply Route.dropped
    unfold stage
    simp only [PlacedClasses.RowOf] at row
    rw [row]
    simp [global_simps]
  | normal => exact normal fits row
  | named n frame chunk rel place alloc kept spelling test =>
    cases frame
    · exact normal fits row
    · refine .unwind n place alloc kept spelling test ?_
      unfold stage
      simp only [ite_true,PlacedClasses.RowOf] at row
      rw [row]
      simp [global_simps]
  | merge id =>
    obtain ⟨n,_,made⟩ := row
    have tag : (PlacedClasses.read new).out_sec.val = 2 ∧
        (PlacedClasses.read new).offset.val = n.val := by
      simp only [bald_layout_placement.Placement.merge,bald_layout_merge_types.MergeMapId.get,bind_ok,lift] at made
      have same := ParseRun.same made
      rw [← same]
      constructor
      · simp [global_simps]
      · simp
    obtain ⟨out,run,eq⟩ := bald_output_apply_types.merge_exact (stage new)
    have placed : out = some n := (eq n).mpr ⟨tag.1,tag.2.symm⟩
    exact .merged (placed ▸ run)

/-- The unextracted loop supplies the decisions, run bases and merges,
and stores the result of place_class at the same coordinates. No premise
decodes a placement target or rules out the frame decision. -/
theorem binned {s : BaldStage.Sections} {rows : DriverProductionFramesCollect.Rows}
    (packed : ∀ f i row, s.placements f i = some row →
      ∃ (M : Type) (merges : core.ops.function.Fn M FileMergeId MergeMapId) (merge : M)
        (starts : Slice (OutputSectionId × Std.U64)) (old new : PackedClass) (c : SecClass),
        Decision r f i c ∧ old.get = ok c ∧ PlacedClasses.Fit merges merge starts c ∧
        (∀ x ∈ starts.val, x.1.val < 2^32 - 3) ∧
        runs.place_class merges old starts merge = ok new ∧ row = stage new)
    (borrow : ∀ f ps i p, rows.val[f]? = some ps → ps.val[i]? = some p →
      ∃ row, s.placements f i = some row ∧ row.out_sec = p.out_sec ∧ row.offset = p.offset)
    (few : rows.val.length ≤ 2^32) (short : ∀ ps ∈ rows.val, ps.val.length ≤ 2^32) :
    Binned r s rows := by
  refine ⟨?_,borrow,few,short⟩
  intro f i row atRow
  obtain ⟨_,_,_,_,_,_,_,decision,code,fit,fits,run,rfl⟩ := packed f i row atRow
  obtain ⟨_,made,route⟩ := place decision code fit fits
  cases ParseRun.same (made.symm.trans run)
  exact route

#print axioms binned
#print axioms place
end DriverProductionFramesPacked
