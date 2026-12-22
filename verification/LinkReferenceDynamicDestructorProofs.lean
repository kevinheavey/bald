import LinkReferenceDynamicCodeGroups
import LinkResolveCorrect

/-! A GCC virtual destructor can own multiple text sections. Check
the family spelling and show that losing COMDAT selection removes
the frame of every variant, including the separate deleting body. -/
namespace LinkReference.Dynamic.Exceptions.CodeGroups
open LinkResolve

theorem variants {sig aliases deleting} (ok : destructorPair sig aliases deleting = true) :
    ∃ stem, (ascii "_ZN").isPrefixOf stem ∧
      (Rtti.Mangled.full .name {rest := stem.drop 2 ++ ascii "E"}).isSome ∧
      sig = stem ++ ascii "D5Ev" ∧
      aliases.Perm [stem ++ ascii "D1Ev",stem ++ ascii "D2Ev"] ∧
      deleting = [stem ++ ascii "D0Ev"] := by
  simp only [destructorPair,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨head,parsed⟩,name⟩,either⟩,body⟩ := ok
  refine ⟨_,head,parsed,name,?_,body⟩
  rcases either with rfl | rfl
  · exact List.Perm.swap ..
  · exact .refl _

private theorem winner {g : Group} {before after : List Group} {seen : List Nat} {i : Nat}
    (absent : g.signature ∉ seen) (first : ∀ p ∈ before, p.signature ≠ g.signature)
    (own : ∀ p ∈ before ++ after, i ∉ p.sections) :
    i ∉ losers seen (before ++ g :: after) := by
  induction before generalizing seen with
  | nil =>
    simp only [List.nil_append] at own ⊢
    rw [losers,ite_eq_right absent,losers_exact]
    rintro ⟨pre,p,post,rfl,mem,_⟩
    exact own p (by simp) mem
  | cons p pre ih =>
    simp only [List.cons_append,List.forall_mem_cons] at first own ⊢
    rw [losers]
    split
    · exact fun h => (List.mem_append.mp h).elim own.1 (ih absent first.2 own.2)
    · exact ih (by simp [Ne.symm first.1,absent]) first.2 own.2

/-- For any section belonging only to this group, frame retention
is exactly first occurrence of the group signature. Thus the two
text sections of a D5 group are selected together. -/
theorem frameSelection {before after : List Group} {g : Group}
    (rs : List Frames.Record) {r : Frames.Record} (member : r.code ∈ g.sections)
    (own : ∀ p ∈ before ++ after, r.code ∉ p.sections) :
    r ∈ frames (losers [] (before ++ g :: after)) rs ↔
      r ∈ rs ∧ ∀ p ∈ before, p.signature ≠ g.signature := by
  simp [frames]
  intro _
  constructor
  · intro kept p prior same
    exact kept ((losers_exact ..).mpr ⟨before,g,after,rfl,member,.inr ⟨p,prior,same⟩⟩)
  · exact fun first => winner (by simp) first own

end LinkReference.Dynamic.Exceptions.CodeGroups
