import WidthClang

open Aeneas Aeneas.Std Result width
namespace Wasm.Width

theorem test8 (b : Std.U8) :
    ((b &&& 4#u8) != 0#u8) = wide b := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,wide,decide_eq_true_eq]
  exact not_congr ⟨fun e => by simpa using congrArg UScalar.val e,
    fun h => UScalar.eq_of_val_eq (by simpa using h)⟩

theorem first (s : Bytes) (b : Std.U8) (xs : Octets) (bytes : s.val = b::xs) :
    1#usize ≤ s.len ∧ s.index_usize 0#usize = ok b := by
  have len : 1#usize ≤ s.len := by simp [bytes]
  refine ⟨len,?_⟩
  obtain ⟨x,h,x0⟩ := returned (Slice.index_usize_spec s 0#usize (by simp [bytes]))
  have head : s.val[0]? = some b := by simp [bytes]
  have xb : x = b := by
    rw [x0]
    exact (List.getElem?_eq_some_iff.mp head).choose_spec
  exact xb ▸ h

theorem afterCount (s : Bytes) (b : Std.U8) (xs : Octets) (eq : s.val = b::xs) :
    ∃ (n m : Std.Usize) (t : Bytes), s.len - 0#usize = ok n ∧ n - 1#usize = ok m ∧
      core.slice.index.SliceIndexRangeUsizeSlice.index ⟨1#usize,n⟩ s = ok t ∧ t.val = xs := by
  obtain ⟨n,sub,hn,_⟩ := returned (Std.Usize.sub_spec (x := s.len) (y := 0#usize) (by simp))
  have len : n.val = s.val.length := by simpa using hn
  obtain ⟨m,dec,_⟩ := returned (Std.Usize.sub_spec (x := n) (y := 1#usize) (by simp [len,eq]))
  obtain ⟨t,run,content,_⟩ := returned (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ⟨1#usize,n⟩ s (by simp [len,eq]) (by simp [len]))
  refine ⟨n,m,t,sub,dec,run,?_⟩
  rw [content]
  simp [List.slice,len,eq]

abbrev prefixTest (s : Bytes) :=
  core.slice.Slice.strip_prefix (Std.Array.Insts.CoreSliceSlicePattern Std.U8 21#usize)
    core.cmp.PartialEqU8 s clang

theorem dispatch (s : Bytes) (fs : List Import) (memory : Names) (flags : Std.U8)
    (tail : Octets) (eq : s.val = imports fs memory flags tail) :
    prefixTest s = ok none ∨
      ∃ t, prefixTest s = ok (some t) ∧ t.val = flags :: tail := by
  unfold prefixTest
  rw [core.slice.Slice.strip_prefix_u8 _ _ _ clang.to_slice rfl]
  change (ok (if s.val.take 21 = clang.val then
    some (s.cutAt 21).2 else none) = _ ∨ _)
  by_cases hit : s.val.take 21 = clang.val
  · refine .inr ⟨(s.cutAt 21).2,?_,?_⟩
    · simp [hit]
    · simp only [Slice.cutAt, Slice.from_val]
      rw [eq] at hit ⊢
      exact (shortcut _ _ _ _ hit).2
  · exact .inl (by simp [hit])

#print axioms first
#print axioms afterCount
#print axioms dispatch

end Wasm.Width
