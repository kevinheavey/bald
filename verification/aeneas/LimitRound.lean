import LimitLayout
import LimitEncoding

/-! With a valid heap the unsigned cursor is exact. With an aligned
initial size the ceiling division is exact too. These facts turn both
returned operands into their mathematical page counts. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.Limits

theorem cursor {x} (h : HeapOK x) : (want x).val = required x := by
  rw [needVal]
  apply Nat.mod_eq_of_lt
  rcases h.2 with z | small
  · rw [required,z,Nat.add_zero]
    exact lt _
  · exact small.trans_lt (cliSmall x)

theorem mul (a p : Nat) (aligned : a % p = 0) : a / p * p = a :=
  Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero aligned)

theorem exactRound (a p : Nat) (hp : 0 < p) (aligned : a % p = 0) :
    a ⌈/⌉ p = a / p := by
  have eq : p * (a / p) = a := by rw [Nat.mul_comm,mul _ _ aligned]
  apply le_antisymm
  · rw [ceilDiv_le_iff_le_mul hp,eq]
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [eq]
    exact (ceilDiv_le_iff_le_mul hp).mp le_rfl

theorem initial_exact {x} (h : HeapOK x) (r : InitialOK x) :
    (pages x).val = initialPages x := by
  unfold pages start initialPages
  have width : (bounds x.config.page x.memory64).page.val = span x := scale x
  rw [rounded _ _ (positive x.config.page x.memory64),width]
  cases e : x.config.initial with
  | none => simp [cursor h]
  | some n =>
    have a := (r n e).1
    rw [scale] at a
    exact exactRound _ _ (nonzero x) a

theorem covers {x} (h : HeapOK x) (r : InitialOK x) :
    required x ≤ initialPages x * span x := by
  unfold initialPages
  cases e : x.config.initial with
  | none =>
    rw [Nat.mul_comm]
    exact (ceilDiv_le_iff_le_mul (nonzero x)).mp le_rfl
  | some n =>
    obtain ⟨a,lower,_⟩ := r n e
    rw [scale] at a
    rw [mul _ _ a,← cursor h]
    exact lower

theorem maximum_exact {x} (h : HeapOK x) (r : InitialOK x) :
    (cap (grow x)).map UScalar.val = maxPages x := by
  have eq := initial_exact h r
  have z : pages x = 0#u64 ↔ initialPages x = 0 := by
    rw [← eq]
    exact ⟨fun e => e ▸ rfl,fun e => UScalar.eq_of_val_eq e⟩
  cases m : x.config.maximum <;> cases s : x.shared <;> cases p : x.pic <;> by_cases empty : initialPages x = 0 <;>
    simp [grow,growth,cap,maxPages,fixed,m,s,p,bounded,automatic,eq,z,divided,
      growthCap,scale,empty]

theorem grows_iff {x} (h : HeapOK x) (r : InitialOK x) :
    GrowthOK x ↔ ∀ n, maxPages x = some n → initialPages x ≤ n := by
  rw [← maximum_exact h r,← initial_exact h r]
  unfold GrowthOK
  cases cap (grow x) <;> simp

#print axioms cursor
#print axioms initial_exact
#print axioms covers
#print axioms maximum_exact
#print axioms grows_iff
end Wasm.Limits
