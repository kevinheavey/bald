import Batteries.Data.String.Lemmas

/-! What `splitOn` does with a separator of one character. The kernel can't run it on longer texts, so proofs about the claims use this. -/
open String
namespace SplitChar
variable {sep : String} {s : Char}

/-- `splitOnAux`, at a separator or between two. -/
theorem split_aux (one : Pos.Raw.get sep 0 = s) (two : Pos.Raw.next sep 0 = ⟨1⟩) (three : Pos.Raw.atEnd sep ⟨1⟩ = true) (size : s.utf8Size = 1) (l m r : List Char) (acc : List String) : splitOnAux (ofList (l ++ m ++ r)) sep ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m⟩ 0 acc =
    acc.reverse ++ (List.splitOnPPrepend (· == s) r m.reverse).map ofList := by
  unfold splitOnAux
  cases r with
  | nil =>
    have e := extract_of_valid l m []
    simp only [List.append_nil] at e ⊢
    rw [ite_eq_left (by simp [-ofList_append, atEnd_iff, rawEndPos_ofList])]
    simp [-ofList_append, e]
  | cons c r =>
    have g := get_of_valid (l ++ m) (c :: r)
    have n := next_of_valid (l ++ m) c r
    have e := extract_of_valid l m (c :: r)
    simp only [utf8Len_append, List.headD_cons] at g n
    have pos := Char.utf8Size_pos c
    rw [ite_eq_right (by simp [-ofList_append, atEnd_iff, rawEndPos_ofList]; omega)]
    rw [g, n, one, two, List.splitOnPPrepend_cons_eq_ite]
    by_cases h : c = s
    · have h := h.symm
      subst h
      rw [ite_eq_left (by simp), ite_eq_left three]
      have back : (⟨utf8Len l + utf8Len m + s.utf8Size⟩ : Pos.Raw).unoffsetBy ⟨1⟩ = ⟨utf8Len l + utf8Len m⟩ := by
        simp [Pos.Raw.unoffsetBy, size]
      rw [back, e]
      have := split_aux one two three size (l ++ m ++ [s]) [] r (ofList m :: acc)
      simpa [Nat.add_assoc] using this
    · rw [ite_eq_right (by simp [h]), ite_eq_right (by simp [h])]
      have zero : (⟨utf8Len l + utf8Len m⟩ : Pos.Raw).unoffsetBy 0 = ⟨utf8Len l + utf8Len m⟩ := by simp [Pos.Raw.unoffsetBy]
      rw [zero, n]
      have := split_aux one two three size l (m ++ [c]) r acc
      simpa [Nat.add_assoc] using this
termination_by r.length

/-- **`splitOn` splits the characters.** The first four facts are there by `decide` for any separator in ASCII. -/
theorem split_char (one : Pos.Raw.get sep 0 = s) (two : Pos.Raw.next sep 0 = ⟨1⟩) (three : Pos.Raw.atEnd sep ⟨1⟩ = true) (size : s.utf8Size = 1) (some_ : (sep == "") = false)
    (x : String) : x.splitOn sep = (x.toList.splitOnP (· == s)).map ofList := by
  unfold splitOn
  rw [ite_eq_right (by simp [some_])]
  simpa using split_aux one two three size [] [] x.toList []

#print axioms split_char
end SplitChar
