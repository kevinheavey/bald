import RelrCursor
import RelrDecodeBounds

/-! Simulate the outer slice iterator, including late rejection after
successful pushes. The first entry is handled outside the Rust loop. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Reader
open RustDecode

abbrev numbers (xs : List Chunk) := xs.map fun a => (word a).val

/-- An ordinary return agrees with the codec. The model's vector length
error requires an input whose worst-case expansion exceeds usize. -/
def Outcome (run : Result (Option Places)) (expected : Option (List Nat)) (bound : Nat) : Prop :=
  (∃ result, run = ok result ∧ result.map values = expected ∧
    ∀ v ∈ result, v.val.length ≤ bound) ∨
  (run = fail .maximumSizeExceeded ∧ Std.Usize.max < bound)

private theorem enlarge {run expected small big} (h : Outcome run expected small)
    (le : small ≤ big) : Outcome run expected big := by
  rcases h with ⟨r, e, v, n⟩ | ⟨e, n⟩
  · exact .inl ⟨r, e, v, fun x hx => Nat.le_trans (n x hx) le⟩
  · exact .inr ⟨e, Nat.lt_of_lt_of_le n le⟩

theorem nextItem {α : Type} (s : Slice α) (i : Nat) (x : α) (xs : List α)
    (eq : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (some x, ⟨s, i+1⟩) := by
  have lt : i < s.val.length := by
    have := congrArg List.length eq
    simp at this
    omega
  have get : s.val[i] = x := by
    have h : s.val[i]? = some x := by rw [← List.head?_drop, eq]; rfl
    simpa [lt] using h
  simp [core.slice.iter.IteratorSliceIter.next, lt]
  exact get

theorem words (s : Slice Chunk) (i : Nat) (c : decode.Cursor) (out : Places)
    (xs : List Chunk) (eq : s.val.drop i = xs) :
    Outcome (decode.decode_loop0 ⟨s, i⟩ c out)
      ((checked (cursorVal c) (numbers xs)).map (values out ++ ·))
      (out.val.length + 63*xs.length) := by
  induction xs generalizing i c out with
  | nil =>
    have endOf : s.val.length ≤ i := by simpa using eq
    have stop : core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (none, ⟨s, i⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, Nat.not_lt.mpr endOf]
    left
    refine ⟨some out, ?_, by simp [checked, numbers], by simp⟩
    unfold decode.decode_loop0
    rw [loop.eq_1]
    simp [decode.decode_loop0.body, stop]
  | cons x xs ih =>
    have step := nextItem s i x xs eq
    have tail : s.val.drop (i+1) = xs := by rw [← List.drop_drop, eq]; rfl
    simp only [numbers, List.map_cons, List.length_cons]
    rcases read c x (numbers xs) with ⟨bad, reject⟩ |
      ⟨base, bits, cursor, n, good, width, room, fit, _, _, accepted⟩
    · left
      refine ⟨none, ?_, by rw [reject]; rfl, by simp⟩
      unfold decode.decode_loop0
      rw [loop.eq_1]
      simp [decode.decode_loop0.body, step, bad, core.option.Try.branch,
        core.option.FromResidual.from_residual]
    · have len := expanded_length n base.val bits.val
      rcases bitmapLoop base bits out n width room fit with ⟨v, run, added⟩ | ⟨failRun, full⟩
      · have progress : decode.decode_loop0 ⟨s, i⟩ c out =
            decode.decode_loop0 ⟨s, i+1⟩ (some cursor) v := by
          unfold decode.decode_loop0
          rw [loop.eq_1]
          simp [decode.decode_loop0.body, step, good, core.option.Try.branch, run]
        rw [progress, accepted]
        have count := congrArg List.length added
        simp only [values, List.length_map, List.length_append] at count
        have result := enlarge (ih (i+1) (some cursor) v tail)
          (big := out.val.length + 63 * (xs.length + 1)) (by omega)
        simpa only [cursorVal, Option.map_some, added, Option.map_map, Function.comp_def,
          List.append_assoc] using result
      · right
        simp only [values, List.length_append, List.length_map] at full
        refine ⟨?_, by omega⟩
        unfold decode.decode_loop0
        rw [loop.eq_1]
        simp [decode.decode_loop0.body, step, good, core.option.Try.branch, failRun]

end Relr.Extracted.Reader
