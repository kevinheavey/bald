import Straight
import PerformancePolicy

/-! A command with too few or too many inputs for the small dynamic-link
estimate can skip counting its shared libraries. -/
open Aeneas Aeneas.Std Result bald_performance_policy
namespace EstimateSmall
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

theorem counts_need_small_input (p : estimate.EstimatePolicy) (inputs direct libraries : Std.Usize)
    (fits : p.small_dynamic_min_direct_files.val + p.small_dynamic_min_libraries.val ≤ Std.Usize.max)
    (part : direct.val + libraries.val ≤ inputs.val) :
    ∃ counts small, p.small_dynamic_input_counts inputs direct libraries = ok counts ∧
      p.may_be_small_dynamic inputs = ok small ∧ (counts = true → small = true) := by
  have total : ∃ z, p.small_dynamic_min_direct_files + p.small_dynamic_min_libraries = ok z ∧
      Std.Usize.wrapping_add p.small_dynamic_min_direct_files p.small_dynamic_min_libraries = z ∧
      z.val = p.small_dynamic_min_direct_files.val + p.small_dynamic_min_libraries.val := by
    have run := Straight.add p.small_dynamic_min_direct_files p.small_dynamic_min_libraries (by scalar_tac)
    refine ⟨_,run,rfl,?_⟩
    have := UScalar.add_equiv p.small_dynamic_min_direct_files p.small_dynamic_min_libraries
    rw [run] at this
    exact this.2.1
  obtain ⟨z,run,run',size⟩ := total
  have need : ∃ small, p.may_be_small_dynamic inputs = ok small ∧
      (small = true ↔ z.val ≤ inputs.val ∧ inputs.val ≤ p.small_dynamic_max_inputs.val) := by
    simp only [estimate.EstimatePolicy.may_be_small_dynamic,run,run',lift,bind_ok,
      core.ops.range.RangeInclusive.new,core.ops.range.RangeInclusive.contains]
    by_cases a : z.val ≤ inputs.val <;> by_cases b : inputs.val ≤ p.small_dynamic_max_inputs.val <;>
      simp [core.cmp.impls.PartialOrdUsize.le,a,b]
  obtain ⟨small,done,iff⟩ := need
  have counted : ∃ counts, p.small_dynamic_input_counts inputs direct libraries = ok counts ∧
      (counts = true → inputs.val ≤ p.small_dynamic_max_inputs.val ∧
        p.small_dynamic_min_direct_files.val ≤ direct.val ∧ p.small_dynamic_min_libraries.val ≤ libraries.val) := by
    rw [estimate.EstimatePolicy.small_dynamic_input_counts]
    split
    · split
      · exact ⟨_,rfl,by simp only [decide_eq_true_eq]; scalar_tac⟩
      · exact ⟨_,rfl,by simp⟩
    · exact ⟨_,rfl,by simp⟩
  obtain ⟨counts,run,bounds⟩ := counted
  refine ⟨counts,small,run,done,fun h => iff.mpr ?_⟩
  have := bounds h
  omega

theorem production_counts_need_small_input (inputs direct libraries : Std.Usize)
    (part : direct.val + libraries.val ≤ inputs.val) :
    ∃ p counts small, estimate.PRODUCTION = ok p ∧ p.small_dynamic_input_counts inputs direct libraries = ok counts ∧
      p.may_be_small_dynamic inputs = ok small ∧ (counts = true → small = true) := by
  have built : ∃ p, estimate.PRODUCTION = ok p ∧ p.small_dynamic_min_direct_files = 6#usize ∧
      p.small_dynamic_min_libraries = 4#usize := by
    rw [estimate.PRODUCTION]
    straight [Straight.bvMk]
    exact ⟨_,rfl,rfl,rfl⟩
  obtain ⟨p,run,a,b⟩ := built
  obtain ⟨counts,small,h⟩ := counts_need_small_input p inputs direct libraries (by rw [a,b]; scalar_tac) part
  exact ⟨p,counts,small,run,h⟩

#print axioms counts_need_small_input
#print axioms production_counts_need_small_input

end EstimateSmall
