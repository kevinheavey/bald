import Batteries.Data.String.Lemmas

/-! What `splitOn "$"` does to a name. The claim about PE files uses it for the names of sections. -/
open String
namespace SplitDollar

/-- `splitOnAux`, at a `$` or between two. -/
theorem split_aux (l m r : List Char) (acc : List String) : splitOnAux (ofList (l ++ m ++ r)) "$" ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m⟩ 0 acc =
    acc.reverse ++ (List.splitOnPPrepend (· == '$') r m.reverse).map ofList := by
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
    have one : Pos.Raw.get "$" 0 = '$' := by decide
    have two : Pos.Raw.next "$" 0 = ⟨1⟩ := by decide
    have three : Pos.Raw.atEnd "$" ⟨1⟩ = true := by decide
    rw [g, n, one, two, List.splitOnPPrepend_cons_eq_ite]
    by_cases h : c = '$'
    · subst h
      rw [ite_eq_left (by simp), ite_eq_left three]
      have back : (⟨utf8Len l + utf8Len m + '$'.utf8Size⟩ : Pos.Raw).unoffsetBy ⟨1⟩ = ⟨utf8Len l + utf8Len m⟩ := by
        simp [Pos.Raw.unoffsetBy, show '$'.utf8Size = 1 from by decide]
      rw [back, e]
      have := split_aux (l ++ m ++ ['$']) [] r (ofList m :: acc)
      simpa [Nat.add_assoc] using this
    · rw [ite_eq_right (by simp [h]), ite_eq_right (by simp [h])]
      have zero : (⟨utf8Len l + utf8Len m⟩ : Pos.Raw).unoffsetBy 0 = ⟨utf8Len l + utf8Len m⟩ := by simp [Pos.Raw.unoffsetBy]
      rw [zero, n]
      have := split_aux l (m ++ [c]) r acc
      simpa [Nat.add_assoc] using this
termination_by r.length

theorem split_dollar (s : String) : s.splitOn "$" = (s.toList.splitOnP (· == '$')).map ofList := by
  unfold splitOn
  rw [ite_eq_right (by decide)]
  simpa using split_aux [] [] s.toList []


theorem joined : ∀ l : List (List Char), "$".intercalate (l.map ofList) = ofList (['$'].intercalate l)
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    have := joined (b :: l)
    simp only [List.map_cons] at this ⊢
    rw [intercalate_cons_cons, this, List.intercalate_cons_cons]
    apply String.ext
    simp only [toList_append, toList_ofList]
    rfl

theorem first_dollar : ∀ l : List Char, '$' ∈ l → ∃ a b, l = a ++ '$' :: b ∧ '$' ∉ a
  | c :: l, mem => by
    by_cases h : c = '$'
    · exact ⟨[], l, by rw [h]; rfl, by simp⟩
    · obtain ⟨a, b, e, no⟩ := first_dollar l (by simpa [Ne.symm h] using mem)
      exact ⟨c :: a, b, by rw [e]; rfl, by simp [Ne.symm h, no]⟩

/-- The part of a name before its first `$`, and all after it. -/
theorem split_first {s first : String} {rest : List String} (h : s.splitOn "$" = first :: rest) :
    rest = [] ∧ '$' ∉ s.toList ∨ '$' ∉ first.toList ∧ s.toList = first.toList ++ '$' :: ("$".intercalate rest).toList := by
  rw [split_dollar] at h
  by_cases mem : '$' ∈ s.toList
  · obtain ⟨a, b, e, no⟩ := first_dollar _ mem
    have free : ∀ x ∈ a, (x == '$') = false := fun x hx => by simp only [beq_eq_false_iff_ne]; rintro rfl; exact no hx
    rw [e, List.splitOnP_append_cons_of_forall_mem free '$' (by simp)] at h
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [joined, show b.splitOnP (· == '$') = b.splitOn '$' from rfl, List.intercalate_splitOn, toList_ofList, toList_ofList]
    exact .inr ⟨no, e⟩
  · rw [List.splitOnP_eq_singleton (fun x hx => by simp; rintro rfl; exact mem hx)] at h
    simp at h
    exact .inl ⟨h.2, mem⟩

#print axioms split_first
end SplitDollar
