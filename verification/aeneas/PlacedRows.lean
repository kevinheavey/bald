import BaldStageTables
import DeliverRoutines

/-! What the parallel binner writes for a section, and what the later stages read back. -/
open Aeneas Aeneas.Std Result
namespace PlacedRows
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The row has the section and the offset of the run, moved by the place in it. -/
theorem placed_exact (starts : Slice (bald_layout_bin_serial.bald_layout_merge_types.OutputSectionId × Std.U64)) (run : Std.Usize) (rel : Std.U64)
    {i : bald_layout_bin_serial.bald_layout_merge_types.OutputSectionId} {start : Std.U64} (here : starts.val[run.val]? = some (i,start))
    (room : start.val + rel.val < 2^64) : ∃ p, bald_layout_bin_serial.runs.placed starts run rel = ok p ∧
      p.out_sec.val + i.val = 2^32 - 1 ∧ p.offset.val = start.val + rel.val := by
  obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
  obtain ⟨sum,add,wrap,value⟩ := Straight.plus64 start rel (by scalar_tac)
  have read : Slice.index_usize starts run = ok (i,start) := by
    rw [Slice.index_usize,Slice.getElem?_Usize_eq,here]
  refine ⟨⟨~~~i,sum⟩,?_,?_,value⟩
  · unfold bald_layout_bin_serial.runs.placed
    rw [read]
    simp only [bind_ok,lift,core.convert.IntoFrom.into,bald_layout_bin_serial.bald_layout_merge_types.OutputSectionId.get,
      bald_layout_bin_serial.bald_layout_placement.PlacementTarget.Insts.CoreConvertFromOutputSectionId,
      bald_layout_bin_serial.bald_layout_placement.PlacementTarget.Insts.CoreConvertFromOutputSectionId.from]
    simp only [uncurry]
    first | (rw [add,bind_ok]) | rw [wrap]
  · show (~~~i.bv).toNat + i.val = _
    rw [BitVec.toNat_not]
    have := i.hBounds
    show 2^32 - 1 - i.val + i.val = _
    scalar_tac

/-- Later stages find the section and the offset in such a row. -/
theorem row_spot {σ : Type} [bald_output_apply_types.Foreign σ] {s : BaldStage.Sections} {m : BaldStage.Match} {b : BaldStage.Binding σ}
    {i : LinkResolve.Input} {es : List LinkReference.Entities.Entry} {file sec k : Nat} {p : bald_output_apply_types.bald_layout_placement.Placement}
    (lt : file < m.slots.length) (row : s.placements file sec = some p) (small : k < 2^32 - 3) (target : p.out_sec.val + k = 2^32 - 1) :
    BaldStage.Spot s m b i es (m.section file sec) (k,p.offset.val) := by
  obtain ⟨r,run,found⟩ := bald_output_apply_types.output_exact p.out_sec
  let o : bald_output_apply_types.bald_layout_merge_types.OutputSectionId := (⟨BitVec.ofNat 32 k⟩ : Std.U32)
  have value : (show Std.U32 from o).val = k := by
    show (BitVec.ofNat 32 k).toNat = k
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have some_ : r = some o := (found o).mpr ⟨by omega,by
    show (show Std.U32 from o).val + p.out_sec.val = _
    rw [value]; omega⟩
  rw [some_] at run
  have := BaldStage.Spot.whole (b := b) (i := i) (es := es) lt row run
  rwa [show o.val = k from value] at this

#print axioms placed_exact
#print axioms row_spot
end PlacedRows
