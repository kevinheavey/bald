import DriverVisibilityFit

/-! The condition "visibility" of `Chosen` in a link that exports names. Bald's value counts only for the names that other modules can see, so a name that --exclude-libs hides
can have any. -/
namespace SelectionVisible
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverVisibilityFit (RegularRows)
variable {p : Selection} {c : Chosen} {log : List Note}

/-- **No name that can be exported has another visibility than in the Lean linker**, if objects define all of them and Bald gives each name that the notes leave visible the visibility
that they ask for (`BindFinish.visible_exact`). `DriverVisibilityFit.choice` has the notes and `rows` of a link. -/
theorem shown_open (rows : RegularRows p log) (agree : ∀ (n : String) v, c.visibility[n]? = some v → noted log n = 0 ∨ noted log n = 3 → v = noted log n)
    (regular : ∀ k ∈ exportable p.options p.link, ∃ f i, p.link.source.globals[k]!.owner = .regular f i) : c.shown p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k mem
  obtain ⟨key,bad⟩ := List.mem_filter.mp mem
  obtain ⟨f,i,owner⟩ := regular k key
  unfold exportable exportedFor at key
  split at key
  · cases key
  obtain ⟨range,check⟩ := List.mem_filter.mp key
  have lt := List.mem_range.mp range
  let g := p.link.source.globals[k]!
  have at_ : p.link.source.globals[k]? = some g := by simp [g,lt]
  have seen : g.visibility = 0 ∨ g.visibility = 3 := by
    simp only [Bool.and_eq_true_iff,Bool.or_eq_true,beq_iff_eq] at check
    exact check.1.1.1
  have same : noted log g.name = g.visibility := by
    rcases rows k g at_ f i owner with e | e
    · exact e.symm
    · rw [e] at seen
      unfold strict at seen
      split at seen
      · omega
      · next h => simp at h seen; omega
  have global : p.link.isGlobal k = true := by simp [Linkage.isGlobal,lt]
  change (c.visibility[p.link.name k]?).any (· != p.plan.visibility k % 4) = true at bad
  simp only [Linkage.name,Selection.plan,Plan.visibility,global,ite_true] at bad
  change (c.visibility[g.name]?).any (· != g.visibility % 4) = true at bad
  cases found : c.visibility[g.name]? with
  | none => simp [found] at bad
  | some v =>
    have value := agree _ _ found (by rw [same]; exact seen)
    simp [found,value,same,Nat.mod_eq_of_lt (show g.visibility < 4 by omega)] at bad

#print axioms shown_open
end SelectionVisible
