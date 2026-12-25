import LibraryNames
import SystemLinkProviderProofs

/-! The stage for shared libraries and the choice of definitions mean the same symbol of a library by a name. -/
namespace SystemLink.Stages

/-- The symbol that supplies a name is the first one that answers to it, unless the layout gives the name. -/
theorem supplier_first (o : Outlook) (f : SharedFile) {n : String} (free : n ∉ o.supplied) :
    (f.supplier o n).map (f.symbols[·]!) = (firsts f)[n]? := by
  have same (i : Nat) : f.answersTo o n i = decide (n ∈ answers f.symbols[i]!) := by
    unfold SharedFile.answersTo answers
    generalize f.symbols[i]! = s
    dsimp only
    have flip (a : String) : (a == n) = decide (n = a) := by rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]; exact eq_comm
    by_cases own : s.name = n
    · have c : o.supplied.contains s.name = false := by simpa [own] using free
      rw [c]
      cases s.defined <;> cases s.hidden <;> cases s.version <;> simp [own,flip]
    · have other : ¬ n = s.name := fun e => own e.symm
      cases s.defined <;> cases s.hidden <;> cases s.version <;> simp [other,flip]
  rw [firsts_get]
  unfold SharedFile.supplier
  have rows : f.symbols.toList = (List.range f.symbols.size).map (f.symbols[·]!) := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      have : i < f.symbols.size := by simpa using h
      simp [this]
  rw [rows,List.find?_map]
  congr 2
  funext i
  exact same i

#print axioms supplier_first
end SystemLink.Stages
