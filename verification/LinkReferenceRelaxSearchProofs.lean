import LinkReferenceRelaxSearch

/-! Soundness, completeness and optimality of the finite relaxation search.
The bound is a proof obligation at each use of pruning. -/
namespace LinkReference.RelaxSearch

theorem covers_self (x : Score) : covers x x := by simp [covers]

theorem covers_trans {x y z : Score} (a : covers x y) (b : covers y z) : covers x z := by
  simp [covers] at *
  omega

private theorem reverse {x y : Score} (h : ¬covers x y) : covers y x := by
  simp [covers] at *
  omega

namespace Problem
variable {α β : Type} (p : Problem α β)

private theorem preferred (a b : Option β) :
    p.Best (fun x => a = some x ∨ b = some x) (p.prefer a b) := by
  cases a <;> cases b <;> simp [Best,prefer,covers_self]
  split
  · rename_i h
    simp
    rintro _ (rfl|rfl)
    · exact covers_self _
    exact h
  · rename_i h
    simp
    rintro _ (rfl|rfl)
    · exact reverse h
    exact covers_self _

private theorem sweep {γ : Type} (f : Option β → γ → Option β)
    (valid : γ → β → Prop) (row : List γ) (initial : Option β)
    (step : ∀ b o, p.Best (fun x => b = some x ∨ valid o x) (f b o)) :
    p.Best (fun x => initial = some x ∨ ∃ o ∈ row, valid o x) (row.foldl f initial) := by
  induction row generalizing initial with
  | nil => cases initial <;> simp [Best,covers_self]
  | cons o row ih =>
    rw [List.foldl_cons]
    obtain ⟨sound,best⟩ := ih (f initial o)
    obtain ⟨first,top⟩ := step initial o
    constructor
    · intro x found
      rcases sound x found with start|⟨u,mem,yes⟩
      · rcases first x start with old|new
        · exact .inl old
        exact .inr ⟨o,by simp,new⟩
      exact .inr ⟨u,List.mem_cons_of_mem _ mem,yes⟩
    · intro x yes
      have earlier : initial = some x ∨ valid o x ∨ ∃ u ∈ row, valid u x := by
        simpa using yes
      rcases earlier with old | new | later
      · obtain ⟨y,found,le⟩ := top x (.inl old)
        obtain ⟨z,chosen,le'⟩ := best y (.inl found)
        exact ⟨z,chosen,covers_trans le' le⟩
      · obtain ⟨y,found,le⟩ := top x (.inr new)
        obtain ⟨z,chosen,le'⟩ := best y (.inl found)
        exact ⟨z,chosen,covers_trans le' le⟩
      exact best x (.inr later)

private theorem blocked {rows acc} (possible : p.Necessary) (stop : ¬p.possible rows acc)
    (b : Option β) : p.Best (fun x => b = some x ∨ p.Feasible rows acc x) b := by
  refine ⟨fun x eq => .inl eq,?_⟩
  rintro x (eq|ok)
  · exact ⟨x,eq,covers_self _⟩
  exact False.elim (stop (possible _ _ x ok))

private theorem searched (safe : p.Bounded) (possible : p.Necessary) (rows : List α) (acc : List α) (b : Option β) :
    p.Best (fun x => b = some x ∨ p.Feasible rows acc x) (p.search rows acc b) := by
  induction rows generalizing acc b with
  | nil =>
    have leaf (x : β) : p.Feasible [] acc x ↔ p.run acc = some x := by
      constructor
      · rintro ⟨_,plan,ok⟩
        cases plan
        exact ok
      exact fun h => ⟨acc,.leaf,h⟩
    rw [search]
    split
    · simp only [leaf]
      exact p.preferred _ _
    exact p.blocked possible (by assumption) b
  | cons row rows ih =>
    rw [search]
    split
    · rename_i halt
      rcases Bool.or_eq_true_iff.mp halt with no|stop
      · exact p.blocked possible (by simpa using no) b
      simp only [done,Option.any_eq_true] at stop
      obtain ⟨y,rfl,limit,bound,le⟩ := stop
      refine ⟨fun x eq => .inl eq,?_⟩
      rintro x (eq|⟨result,plan,found⟩)
      · cases eq
        exact ⟨_,rfl,covers_self _⟩
      exact ⟨_,rfl,covers_trans le (safe _ _ _ bound _ plan _ found)⟩
    · have branch (x : β) : p.Feasible (row::rows) acc x ↔
          ∃ o ∈ p.options row, p.Feasible rows (add o acc) x := by
        constructor
        · rintro ⟨result,plan,ok⟩
          cases plan with
          | step mem tail => exact ⟨_,mem,result,tail,ok⟩
        rintro ⟨o,mem,result,tail,ok⟩
        exact ⟨result,.step mem tail,ok⟩
      simp only [branch]
      exact p.sweep _ (fun o x => p.Feasible rows (add o acc) x) (p.options row) b
        (fun best o => ih _ best)

theorem optimal (safe : p.Bounded) (rows : List α)
    (possible : p.Necessary := by intro _ _ _ _; rfl) :
    p.Best (p.Feasible rows []) (p.maximize rows) := by
  simpa [maximize] using p.searched safe possible rows [] none

end Problem
end LinkReference.RelaxSearch
