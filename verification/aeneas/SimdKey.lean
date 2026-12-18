import Keyed

open Aeneas Aeneas.Std Result Error keyed

namespace Key

private theorem limit : NH_CHUNK_WORDS * 8#usize = ok 8192#usize := by
  unfold NH_CHUNK_WORDS
  change UScalar.tryMk .Usize _ = ok _
  unfold UScalar.tryMk UScalar.tryMkOpt
  split
  · congr 1
  · scalar_tac

/-- The probe extracts only the upper bound, chunking and keyed word
read. A complete word can only select a key at the same valid index. -/
theorem word (keys : NameHashKeys) (s : Slice Std.U8) (i : Std.Usize)
    (small : s.val.length ≤ 8192) (valid : i.val < s.val.length / 8) :
    ∃ (words : Slice (Std.Array Std.U8 8#usize)) (rest : Slice Std.U8),
      core.slice.Slice.as_chunks 8#usize s = ok (words, rest) ∧
      i.val < keys.val.length ∧
      words.val[i.val]!.val = (s.val.drop (8 * i.val)).take 8 ∧
      keyed.read keys s i = ok (some (core.num.U64.wrapping_add
        (core.num.U64.from_le_bytes words.val[i.val]!) keys.val[i.val]!)) := by
  have hk : i.val < keys.val.length := by
    have len : keys.val.length = 1026 := by simp
    omega
  have chunks : ∃ (words : Slice (Std.Array Std.U8 8#usize)) (rest : Slice Std.U8),
      core.slice.Slice.as_chunks 8#usize s = ok (words, rest) ∧
      i.val < words.val.length ∧
      words.val[i.val]!.val = (s.val.drop (8 * i.val)).take 8 := by
    unfold core.slice.Slice.as_chunks
    rw [ite_eq_right (show (8#usize).val ≠ 0 by simp)]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · simpa using valid
    · simp [getElem!_pos, valid, Nat.mul_comm]
  obtain ⟨words, rest, h, hw, bytes⟩ := chunks
  refine ⟨words, rest, h, hk, bytes, ?_⟩
  simp [keyed.read, limit, small, h, read.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call,
    Slice.index_usize, core.slice.Slice.get_unchecked, hw, List.getElem?_eq_getElem hk,
    getElem!_pos, lift, Array.to_slice]

/-- A bad index fails the checked word lookup before reaching the unchecked key. -/
theorem invalid (keys : NameHashKeys) (s : Slice Std.U8) (i : Std.Usize)
    (small : s.val.length ≤ 8192) (bad : s.val.length / 8 ≤ i.val) :
    keyed.read keys s i = fail .arrayOutOfBounds := by
  simp [keyed.read, limit, small, core.slice.Slice.as_chunks,
    read.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call, Slice.index_usize, Nat.not_lt.mpr bad]

#print axioms word
#print axioms invalid

end Key
