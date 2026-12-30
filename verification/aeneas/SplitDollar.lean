import SplitChar

/-! What `splitOn "$"` does to a name. The claim about PE files uses it for the names of sections. -/
open String
namespace SplitDollar

theorem split_dollar (s : String) : s.splitOn "$" = (s.toList.splitOnP (· == '$')).map ofList := SplitChar.split_char (by decide) (by decide) (by decide) (by decide) (by decide) s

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
