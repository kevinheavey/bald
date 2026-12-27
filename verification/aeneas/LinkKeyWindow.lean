import LinkKeyWords

/-! The borrowed array is shared across shards. Rust indexes it by the
first word and the size of its output buffer. Even a zero-sized range
at the end of the array selects exactly the requested words. -/
open Aeneas Aeneas.Std Result KeyBitmap LinkReference.Slots
namespace LinkReference.Keys
set_option maxHeartbeats 3500000

variable {xs : List Std.U8} {width first count : Std.Usize} {bases : Bases}

theorem selected_words (xs : List Std.U8) (inside : first.val + count.val ≤ width.val) :
    (groupsAt xs 0 width).val.slice first.val (first.val+count.val) =
      (groupsAt xs first.val count).val := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < count.val
  · rw [List.getElem?_slice _ _ _ _ (by rw [groups_length]; omega)]
    simp only [groupsAt,Slice.from_val,List.getElem?_map,List.getElem?_range h,
      List.getElem?_range (show first.val+i < width.val by omega),Option.map_some,Nat.zero_add]
  · rw [List.getElem?_eq_none (by rw [List.slice_length,groups_length]; omega),
      List.getElem?_eq_none (by rw [groups_length]; omega)]

theorem select_range (xs : List Std.U8) (inside : first.val + count.val ≤ width.val)
    (bl : bases.val.length = count.val) (bits : Bits) (seed : Std.U32) :
    number_range (groupsAt xs 0 width) first bases bits seed =
      number_keys (groupsAt xs first.val count) bases bits seed := by
  have fit : first.val + (Slice.len bases).val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq,Slice.len_val,Slice.length,bl]
    exact inside.trans (by scalar_tac)
  obtain ⟨stop,add,h⟩ := returned (UScalar.add_spec (x := first) (y := Slice.len bases) fit)
  rw [Slice.len_val,Slice.length,bl] at h
  have range : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨first,stop⟩
        (groupsAt xs 0 width) = ok (groupsAt xs first.val count) := by
    rw [core.slice.index.SliceIndexRangeUsizeSlice.index,ite_eq_left]
    · rw [Result.ok.injEq,Slice.eq_iff,Slice.from_val,h]
      exact selected_words xs inside
    · simp only [UScalar.le_equiv,Slice.length,groups_length,h]
      omega
  simp only [number_range,bothInc add,bind_ok]
  rw [Slice.index_SliceIndexRangeUsizeSliceInst,range,bind_ok]

theorem number_marked {s : Slice Std.U8} {n : Std.Usize} {is : List Nat}
    (run : Marks is (List.replicate n.val 0#u8) s.val)
    (aligned : n.val = width.val*64) (inside : first.val + count.val ≤ width.val)
    (bl : bases.val.length = count.val) {bits : Bits} (wl : bits.val.length = count.val)
    (seed : Std.U32) (fit : seed.val + pop (cells (groupsAt s.val first.val count).val) < 2^32) :
    ∃ total b w, (do
        let gs ← key_words s
        number_range gs first bases bits seed) = ok (total,b,w) ∧
      total.val = seed.val + pop (cells (groupsAt s.val first.val count).val) ∧
      Written bases b 0 (baseAt seed.val (groupsAt s.val first.val count)) ∧
      Written bits w 0 (bitsAt (groupsAt s.val first.val count)) := by
  rw [grouped_all s width (by rw [run.effect.1,List.length_replicate,aligned]),
    bind_ok,select_range _ inside bl]
  exact numbered (binary_at run _ _) seed fit bases bits
    (by rw [groups_length,bl]) (by rw [groups_length,wl])

end LinkReference.Keys
