import ShortArchiveTables
import CoreLinkArchive

/-! Fields of an archive header in examples. The kernel computes neither `trimAsciiEnd` nor `toNat?`. -/
namespace ArchiveSpaces

/-- A text with spaces behind it. -/
theorem trim_to (s t : String) (whole : s.toList = t.toList ++ List.replicate (s.toList.length-t.toList.length) ' ') (bare : t.toList.getLast?.all (!·.isWhitespace) = true) :
    s.trimAsciiEnd.toString = t := by
  obtain ⟨ws,cut,spaces⟩ := Short.trimmed s
  have last := Short.trimmed_last s
  generalize s.trimAsciiEnd.toString = u at cut last
  refine String.toList_injective ?_
  -- Both are the text without the spaces at its end.
  have drop (l r : List Char) (blank : ∀ c ∈ r, c.isWhitespace = true) (full : l.getLast?.all (!·.isWhitespace) = true) :
      (l ++ r).reverse.dropWhile Char.isWhitespace = l.reverse := by
    rw [List.reverse_append,List.dropWhile_append_of_pos (by simpa using blank)]
    cases h : l.reverse with
    | nil => rfl
    | cons c cs =>
      rw [List.getLast?_eq_head?_reverse,h] at full
      simp only [List.head?_cons,Option.all_some,Bool.not_eq_true'] at full
      rw [List.dropWhile_cons_of_neg (by simp [full])]
  have a := drop u.toList ws spaces (by
    cases h : u.toList.getLast? with
    | none => rfl
    | some c => simp [last c h])
  have b := drop t.toList (List.replicate (s.toList.length-t.toList.length) ' ') (by intro c m; rw [List.eq_of_mem_replicate m]; rfl) bare
  rw [← cut] at a
  rw [← whole] at b
  exact List.reverse_inj.mp (a.symm.trans b)

/-- A size as `ar` writes it. -/
theorem decimal_to (s : String) (n : Nat) (whole : s.toList = (Nat.repr n).toList ++ List.replicate (s.toList.length-(Nat.repr n).toList.length) ' ')
    (bare : (Nat.repr n).toList.getLast?.all (!·.isWhitespace) = true) (digits : (Nat.repr n).toList.all Char.isDigit = true) : CoreLink.Archive.decimal s = .ok n := by
  unfold CoreLink.Archive.decimal
  simp only [trim_to s _ whole bare,Nat.toNat?_repr,digits,ite_true]

#print axioms trim_to
#print axioms decimal_to
end ArchiveSpaces
