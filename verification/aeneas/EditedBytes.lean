import LinkBytes
import Straight
import PeLinkEdited

/-! What a writer in Rust leaves alone, in the words of the claim ([PeLinkEdited](../PeLinkEdited.lean)). -/
open Aeneas Aeneas.Std Result
open LinkBytes (bytes)
open PeLink.Meaning (Edited)
namespace EditedBytes

theorem at_place (l : List Std.U8) (i : Nat) : (bytes l).data[i]? = l[i]?.map LinkBytes.raw := by
  unfold bytes
  simp

theorem edited {l m : List Std.U8} {edits : List (Nat × Nat)} (size : m.length = l.length) (others : ∀ i, (∀ e ∈ edits, i < e.1 ∨ e.1+e.2 ≤ i) → m[i]? = l[i]?) :
    Edited (bytes l) (bytes m) edits :=
  ⟨by rw [LinkBytes.bytes_size,LinkBytes.bytes_size,size],fun i free => by rw [at_place,at_place,others i free]⟩

/-- What it does to write into a range of the file. -/
theorem range_put {s t u : Slice Std.U8} {r : core.ops.range.Range Std.Usize} {back}
    (cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s r = ok (t,back)) :
    r.start.val ≤ r.end.val ∧ r.end.val ≤ s.val.length ∧ t.val.length = r.end.val-r.start.val ∧ (back u).val = s.val.setSlice! r.start.val u.val := by
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at cut
  have bounds : r.start.val ≤ r.end.val ∧ r.end.val ≤ s.val.length := by
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at cut
    split at cut
    · rename_i h; exact ⟨by simpa using h.1,by simpa using h.2⟩
    · simp at cut
  obtain ⟨⟨t',back'⟩,run,_,tl,put⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec r s bounds.1 bounds.2)
  have same := cut.symm.trans run
  simp only [Result.ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  exact ⟨bounds.1,bounds.2,tl,by rw [put,Slice.setSlice!_val]⟩

/-- Writing into a range of the file changes nothing else. -/
theorem range_edited {s t u : Slice Std.U8} {r : core.ops.range.Range Std.Usize} {back}
    (cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s r = ok (t,back)) (len : u.val.length = t.val.length) :
    Edited (bytes s.val) (bytes (back u).val) [(r.start.val,r.end.val-r.start.val)] := by
  obtain ⟨lo,hi,tl,put⟩ := range_put (u := u) cut
  rw [put]
  refine edited (by simp) fun i free => ?_
  have free := free _ (.head _)
  dsimp only at free
  rcases free with lt | ge
  · rw [List.setSlice!_getElem?_prefix _ _ _ _ lt]
  · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega)]

#print axioms edited
end EditedBytes
