import PerformancePolicy
import LinkAdoptionMir

open Aeneas Aeneas.Std Result bald_performance_policy.fast_relink
namespace LinkAdoption.Extracted

theorem bytes (p : FastRelinkPolicy) (image : Std.U64) (rust : Bool) :
    p.replace_sooner_bytes image rust ⦃ n => n.val = Mir.bytes image.val rust ⦄ := by
  cases rust <;> simp [FastRelinkPolicy.replace_sooner_bytes, Mir.bytes] <;> step*

theorem objects (p : FastRelinkPolicy) (image : Std.U64) (rust : Bool) :
    p.replace_sooner_objects image rust ⦃ n => n.val = Mir.objects image.val rust ⦄ := by
  cases rust <;> simp [FastRelinkPolicy.replace_sooner_objects, Mir.objects] <;> step*
  all_goals
    simp [core.cmp.impls.OrdU64.clamp, UScalar.clamp, massert]
    split <;> simp_all [Nat.shiftRight_eq_div_pow] <;> try split
    all_goals rcases System.Platform.numBits_eq with h|h <;> simp [h] <;> omega

#print axioms objects
#print axioms bytes

end LinkAdoption.Extracted
