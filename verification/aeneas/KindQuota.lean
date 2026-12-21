import KindProducer

/-! A read may exhaust the input before exhausting the budget. Even
after arbitrarily many calls in that state, the two lengths have
minimum zero and the callback counter stays fixed. -/
open Aeneas Aeneas.Std Result probe
namespace Wasm.Kind.Probe
open Budget

def reported (n b : Std.Usize) :=
  if 0 < b.val ∧ b.val < n.val then b.val + 1 else n.val

theorem report_eq (n b : Std.Usize) :
    reported n b = min n.val (capacity (level b)).val := by
  rw [capacityVal]
  have small : n.val ≤ Std.Usize.max := by scalar_tac
  by_cases zero : b = 0#usize
  · subst b
    simp [level,core.num.Usize.MAX,reported]
    omega
  have pos : 0 < b.val := by scalar_tac
  simp [level,zero,reported,pos]
  split <;> omega

theorem count_le (n b : Std.Usize) : reported n b ≤ n.val := by
  rw [report_eq]
  exact Nat.min_le_left _ _

def At (n b : Std.Usize) (t : Nat) (s : Output) : Prop :=
  ∃ i left, s = state n i left (level b) ∧ i.val = min t (reported n b) ∧
    min (n.val - i.val) left.val = reported n b - t

def Gives (n b : Std.Usize) (t : Nat) (out : Option Line) : Prop :=
  if t < n.val ∧ (b.val = 0 ∨ t < b.val) then
    ∃ i j, out = some (.Diagnostic i j) ∧ i.val = t ∧ j.val = t + 1
  else if t < n.val ∧ t = b.val then out = some (.Notice stop)
  else out = none

theorem last (n b : Std.Usize) (t : Nat) (h : reported n b ≤ t) :
    Gives n b t none := by
  unfold reported at h
  unfold Gives
  split at h <;> split_ifs <;> first | rfl | omega

theorem give (n b i j : Std.Usize) (t : Nat) (h : t < reported n b)
    (num : i.val = t) (calls : j.val = t + 1) :
    Gives n b t (some (if i = level b then .Notice stop else .Diagnostic i j)) := by
  have small : n.val ≤ Std.Usize.max := by scalar_tac
  have lt := lt_of_lt_of_le h (count_le n b)
  by_cases matchCap : i = level b
  · have both := congrArg UScalar.val matchCap
    have ne : b ≠ 0#usize := by
      intro eq; subst b
      simp [level,core.num.Usize.MAX] at both
      omega
    have pos : 0 < b.val := by scalar_tac
    simp [level,ne] at both
    simp [Gives,matchCap,show b.val < n.val by omega,show t = b.val by omega,Nat.ne_of_gt pos]
  · have print : b.val = 0 ∨ t < b.val := by
      by_cases zero : b = 0#usize
      · subst b; simp
      have diff : i.val ≠ b.val := by
        intro eq; exact matchCap (by rw [level,ite_eq_right zero]; exact UScalar.eq_of_val_eq eq)
      unfold reported at h
      split at h <;> omega
    rw [Gives,ite_eq_left ⟨lt,print⟩,ite_eq_right matchCap]
    exact ⟨i,j,rfl,num,calls⟩

theorem initial (n b : Std.Usize) :
    ∃ s, stream n b = ok s ∧ At n b 0 s := by
  exact ⟨_,start n b,0#usize,_,rfl,by simp,by simp [report_eq]⟩

#print axioms report_eq
#print axioms last
#print axioms give
#print axioms initial

end Wasm.Kind.Probe
