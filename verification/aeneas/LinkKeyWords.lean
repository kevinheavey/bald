import LinkKeyChunks

/-! Run the extracted pair of slice borrows on the post-join array. Both
remainders are empty for whole-word partitions. -/
open Aeneas Aeneas.Std Result KeyBitmap
namespace LinkReference.Keys
set_option maxHeartbeats 2400000

private theorem chunks_fit (s : Slice Std.U8) (gs : Groups)
    (eq : s.val = bytesOf gs.val) :
    (gs.val.flatMap (·.val)).length ≤ Std.Usize.max := by
  have len := s.property
  rw [eq,← List.length_map (fun x : Std.U8 => x == 1#u8),flags_from_bytes,cell_length] at len
  have chunks : (gs.val.flatMap (·.val)).length = gs.val.length * 8 := by
    generalize gs.val = rows
    induction rows with
    | nil => rfl
    | cons g tail ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      have h : g.val.length = 8 := by simp
      omega
  omega

theorem borrowed {s : Slice Std.U8} {gs : Groups} (eq : s.val = bytesOf gs.val) :
    key_words s = ok gs := by
  let chunks := Slice.from (gs.val.flatMap (·.val)) (chunks_fit s gs eq)
  have first : s.val = chunks.val.flatMap (·.val) := by
    rw [eq,bytesOf]
    simp [chunks,List.flatMap_assoc]
  have second : chunks.val = gs.val.flatMap (·.val) := by simp [chunks]
  rw [key_words,core.slice.Slice.as_chunks.exact _ _ chunks (by decide) first,bind_ok]
  change Aeneas.Std.bind (core.slice.Slice.as_chunks 8#usize chunks) (fun r => ok r.1) = ok gs
  rw [core.slice.Slice.as_chunks.exact _ _ gs (by decide) second,bind_ok]

theorem grouped_all (s : Slice Std.U8) (count : Std.Usize)
    (aligned : s.val.length = count.val*64) :
    key_words s = ok (groupsAt s.val 0 count) := by
  apply borrowed
  rw [grouped,← aligned]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  by_cases h : i < s.val.length
  · rw [List.getElem?_range h,Option.map_some]
    simp [List.getD_eq_getElem?_getD,h]
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]
    rfl

end LinkReference.Keys
