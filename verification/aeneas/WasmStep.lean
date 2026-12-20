import WasmMask

/-! Production uses half the *ceiling* power. The independent reference
uses the greatest power no larger than the request. At an exact power the
steps differ, but either choice leaves the request unchanged. -/
open Aeneas Aeneas.Std
namespace Wasm.Room

def wanted (n : Nat) := n * 5 / 4 + 65536

def step (n : Nat) := 2^(n.log2 - 2)

def span (n : Nat) := UScalar.roundUp n (step n)

theorem wanted_eq (n : Nat) : wanted n = n + n / 4 + 65536 := by
  unfold wanted
  omega

theorem step_pos (n : Nat) : 0 < step n := by
  unfold step
  positivity

theorem quarters (n : Nat) (big : 4 ≤ n) : 4 * step n = 2^n.log2 := by
  have le : 2 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr big
  rw [step,show (4:Nat) = 2^2 by rfl,← pow_add,Nat.add_sub_cancel' le]

theorem minimal (n : Nat) : n ≤ span n ∧ step n ∣ span n ∧
    ∀ x, step n ∣ x → n ≤ x → span n ≤ x :=
  UScalar.roundUp_spec n _ (step_pos n)

theorem window (n : Nat) (big : 4 < n) :
    4 * step (n-1) < n ∧ n ≤ 8 * step (n-1) := by
  have low := Nat.log2_self_le (n := n-1) (by omega)
  have high := Nat.lt_log2_self (n := n-1)
  rw [pow_succ] at high
  rw [← quarters (n-1) (by omega)] at low high
  omega

theorem log_le {a b : Nat} (pos : 0 < a) (le : a ≤ b) : a.log2 ≤ b.log2 :=
  (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) le)

theorem eitherStep (n : Nat) (large : 4 < n) :
    UScalar.roundUp n (step (n-1)) = span n := by
  by_cases exactPower : n = 2^n.log2
  · have e : (n-1).log2 ≤ n.log2 := log_le (by omega) (by omega)
    have divides (k : Nat) (h : k ≤ n.log2) : 2^k ∣ n := by
      exact exactPower.symm ▸ pow_dvd_pow 2 h
    have a := fixed n ((n-1).log2 - 2) (divides _ (by omega))
    have b := fixed n (n.log2 - 2) (divides _ (by omega))
    exact a.trans b.symm
  · have low := Nat.log2_self_le (n := n) (by omega)
    have same : (n-1).log2 = n.log2 := by
      refine Nat.le_antisymm (log_le (by omega) (by omega)) ?_
      exact (Nat.le_log2 (by omega)).mpr (by omega)
    simp only [span,step,same]

theorem monotone (a b : Nat) (pos : 0 < a) (le : a ≤ b) : span a ≤ span b := by
  have nested : step a ∣ step b :=
    pow_dvd_pow 2 (Nat.sub_le_sub_right (log_le pos le) 2)
  exact (minimal a).2.2 _ (dvd_trans nested (minimal b).2.1)
    (Nat.le_trans le (minimal b).1)

theorem plateau (a b : Nat) (big : 4 < a) (le : a ≤ b) :
    span b = span a ↔ b ≤ span a := by
  have order := monotone a b (by omega) le
  constructor
  · intro same
    exact same ▸ (minimal b).1
  intro below
  have cap : span a ≤ 2^(a.log2 + 1) :=
    (minimal a).2.2 _ (pow_dvd_pow 2 (by omega : a.log2 - 2 ≤ a.log2 + 1))
      (Nat.le_of_lt Nat.lt_log2_self)
  apply Nat.le_antisymm _ order
  apply (minimal b).2.2 _ _ below
  by_cases endPoint : b = 2^(a.log2 + 1)
  · have equal : span a = 2^(a.log2 + 1) := by omega
    have eq : b.log2 = a.log2 + 1 := by rw [endPoint,Nat.log2_two_pow]
    rw [equal,step,eq]
    exact pow_dvd_pow 2 (by omega)
  · have lo := log_le (a := a) (by omega) le
    have hi : b.log2 < a.log2 + 1 := (Nat.log2_lt (by omega)).mpr (by omega)
    rw [step,show b.log2 = a.log2 by omega]
    exact (minimal a).2.1

#print axioms eitherStep
#print axioms plateau
end Wasm.Room
