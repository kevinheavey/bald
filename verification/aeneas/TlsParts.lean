import BaldStageSited

/-! The parts of a target are thread-local exactly if they are in its list of thread-local parts. -/
namespace BaldStage
open LinkObjects LinkPlan LinkReference LinkResolve

theorem Selects.kinds {d : Demand} {t : Target} (h : Selects d t) :
    (∀ p ∈ t.tls, isTls p.flags = true) ∧ (t.tls ≠ [] → ∀ p ∈ t.job.parts, isTls p.flags = false) := by
  cases h with
  | ordinary _ _ => exact ⟨fun p mp => by simp [Target.tls] at mp,fun ne => absurd (by simp [Target.tls]) ne⟩
  | runtime mode prepared =>
    rename_i x
    obtain ⟨⟨j,files⟩,_,rest⟩ := bind_read prepared
    dsimp only at rest
    simp only [List.partition_eq_filter_filter] at rest
    have made : (∀ p ∈ x.tls, isTls p.flags = true) ∧ ∀ p ∈ x.job.parts, isTls p.flags = false := by
      split at rest <;>
      · obtain ⟨_,_,rest⟩ := bind_read rest
        obtain ⟨_,_,rest⟩ := bind_read rest
        simp only [pure,Except.pure,Except.ok.injEq] at rest
        subst rest
        exact ⟨fun p mp => (List.mem_filter.mp mp).2,fun p mp => by simpa using (List.mem_filter.mp mp).2⟩
    exact ⟨made.1,fun _ => made.2⟩

#print axioms Selects.kinds
end BaldStage
