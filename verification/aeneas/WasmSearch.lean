import WasmCandidates

/-! The inverse of the first successful candidate is a ceiling division.
Keep this fact independent of the actual range and overflow bound. -/
open Aeneas Aeneas.Std Result
namespace Wasm.Room

private theorem firstMultiple (n d k : Nat) (pos : 0 < d)
    (hit : n ≤ d * k) (before : d * k < n + d) :
    d * k = UScalar.roundUp n d := by
  obtain ⟨bound,⟨q,eq⟩,least⟩ := UScalar.roundUp_spec n d pos
  have upper := least _ (Nat.dvd_mul_right d k) hit
  apply Nat.le_antisymm _ upper
  rw [eq]
  apply Nat.mul_le_mul_left
  by_contra lt
  have oneMore := Nat.mul_le_mul_left d (show q + 1 ≤ k by omega)
  rw [Nat.mul_add,Nat.mul_one] at oneMore
  omega

private theorem visit (n power : Std.Usize) (r : Quarters)
    (pos : 0 < power.val / 4) (cap : power.val / 4 * 8 ≤ Std.Usize.max)
    (enough : n.val ≤ power.val / 4 * 8)
    (live : r.exhausted = false) (hi : r.end.val = 8) (bound : r.start.val ≤ 8)
    (before : power.val / 4 * r.start.val < n.val + power.val / 4) :
    ∃ x rest, search ⟨r,power⟩ n = ok (some x,rest) ∧
      x.val = UScalar.roundUp n.val (power.val / 4) := by
  obtain ⟨t,x,run,amount,last,more⟩ := nextValue r power live hi bound cap
  rw [findStep _ _ _ _ run]
  by_cases hit : n.val ≤ x.val
  · rw [ite_eq_left hit]
    exact ⟨x,_,rfl,amount.trans (firstMultiple _ _ _ pos (by omega) before)⟩
  rw [ite_eq_right hit]
  have lt : r.start.val < 8 := by
    by_contra h
    rw [show r.start.val = 8 by omega] at amount
    omega
  obtain ⟨inc,unspent⟩ := more lt
  apply visit n power t pos cap enough unspent last (by omega)
  rw [inc,Nat.mul_add,Nat.mul_one]
  omega
termination_by 8 - r.start.val
decreasing_by omega

theorem pick (n power : Std.Usize) (big : 4 < n.val)
    (pow : power.val = 2^(n.val-1).log2)
    (cap : 2^((n.val-1).log2 + 1) ≤ Std.Usize.max) :
    ∃ x rest, search ⟨⟨4#usize,8#usize,false⟩,power⟩ n = ok (some x,rest) ∧
      x.val = span n.val := by
  have q := quarters (n.val-1) (by omega)
  have eq : power.val / 4 = step (n.val-1) := by omega
  have pos := step_pos (n.val-1)
  rw [pow_succ] at cap
  obtain ⟨lo,hi⟩ := window n.val big
  have first : (4#usize).val = 4 := by simp
  rw [← eitherStep n.val big,← eq]
  apply visit n power ⟨4#usize,8#usize,false⟩ (by omega) (by omega) (by omega) rfl (by simp)
  · simp
  · simp only [first]
    omega

#print axioms pick
end Wasm.Room
