import InputPatchRelocs
import Straight

/-! Walk the records of two RELA tables side by side. -/
open Aeneas Aeneas.Std Result bald_input_patch_relocs
namespace RelocRows
set_option linter.unusedSimpArgs false

abbrev Record := Std.Array Std.U8 24#usize

abbrev Rows := core.iter.adapters.enumerate.Enumerate (core.iter.adapters.zip.Zip (core.slice.iter.Iter Record) (core.slice.iter.Iter Record))

def at_ (olds news : Slice Record) (k : Std.Usize) : Rows := ⟨⟨⟨olds,k.val⟩,⟨news,k.val⟩⟩,k⟩

abbrev rowNext := core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
  (core.iter.traits.iterator.IteratorSliceIter Record) (core.iter.traits.iterator.IteratorSliceIter Record))

theorem next_row (olds news : Slice Record) (k : Std.Usize) (ho : k.val < olds.val.length) (hn : k.val < news.val.length) :
    ∃ j, j.val = k.val + 1 ∧ rowNext (at_ olds news k) = ok (some (k,(olds.val[k.val],news.val[k.val])),at_ olds news j) := by
  have cap := olds.property
  obtain ⟨j,inc,_,ij⟩ := Straight.plusSize k 1#usize (by change k.val + 1 ≤ _; scalar_tac)
  have ij : j.val = k.val + 1 := ij
  have a : core.slice.iter.IteratorSliceIter.next ⟨olds,k.val⟩ = ok (some olds.val[k.val],⟨olds,j.val⟩) := by rw [ij]; exact dite_eq_left ho
  have b : core.slice.iter.IteratorSliceIter.next ⟨news,k.val⟩ = ok (some news.val[k.val],⟨news,j.val⟩) := by rw [ij]; exact dite_eq_left hn
  refine ⟨j,ij,?_⟩
  simp only [rowNext,at_,core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    a,b,inc,uncurry,bind_ok,bind_tc_ok]

theorem next_end (olds news : Slice Record) (k : Std.Usize) (ho : ¬ k.val < olds.val.length) :
    rowNext (at_ olds news k) = ok (none,at_ olds news k) := by
  have a : core.slice.iter.IteratorSliceIter.next ⟨olds,k.val⟩ = ok (none,⟨olds,k.val⟩) := dite_eq_right ho
  simp only [rowNext,at_,core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    a,uncurry,bind_ok,bind_tc_ok]

/-- The bytes `a..b` of a record. -/
theorem range (r : Record) (a b : Std.Usize) (order : a.val ≤ b.val) (fits : b.val ≤ 24) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) r ⟨a,b⟩ = ok s ∧
      s.val = (r.val.drop a.val).take (b.val - a.val) := by
  have len : r.val.length = 24 := r.property
  refine ⟨Slice.from (r.val.slice a.val b.val) (by simp [List.slice]; scalar_tac),?_,?_⟩
  · simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice.index,Array.val_to_slice]
    exact ite_eq_left ⟨show a.val ≤ b.val from order,by rw [Slice.length,Array.val_to_slice]; omega⟩
  · rw [Slice.from_val,List.slice]

theorem same_bytes {a b : List Std.U8} : a.map UScalar.val = b.map UScalar.val ↔ a = b :=
  (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

theorem slices_eq (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8,beq_eq_decide,decide_eq_decide.mpr same_bytes]

end RelocRows
