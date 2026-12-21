import Aeneas

/-! Intersecting a word with its predecessor clears the lowest set bit
and preserves every bit above it, independently of the word size. -/
namespace Wasm.Marks

theorem retain (x i : Nat) :
    (x.testBit i = true ∧ (x-1).testBit i = true) ↔
      x.testBit i = true ∧ ∃ j < i, x.testBit j = true := by
  induction i generalizing x with
  | zero =>
    constructor
    · rintro ⟨a,b⟩
      simp at a b
      omega
    · rintro ⟨_,j,hj,_⟩
      omega
  | succ i ih =>
    rw [Nat.testBit_succ,Nat.testBit_succ]
    by_cases odd : x % 2 = 1
    · have half : (x-1)/2 = x/2 := by omega
      have below : ∃ j < i+1, x.testBit j = true :=
        ⟨0,by omega,Nat.mod_two_eq_one_iff_testBit_zero.mp odd⟩
      simp only [half,below,and_self,and_true]
    · have half : (x-1)/2 = x/2-1 := by omega
      rw [half,ih]
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨k,lt,bit⟩
        exact ⟨k+1,by omega,by rwa [Nat.testBit_succ]⟩
      · rintro ⟨k,lt,bit⟩
        cases k with
        | zero => exact (odd (Nat.mod_two_eq_one_iff_testBit_zero.mpr bit)).elim
        | succ k => exact ⟨k,by omega,by rwa [Nat.testBit_succ] at bit⟩

#print axioms retain
end Wasm.Marks
