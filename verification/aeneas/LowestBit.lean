import Straight

/-! Loops that take one bit of a word after another. -/
open Aeneas Aeneas.Std Result
namespace LowestBit

/-- The lowest bit of a number, and the number without it. -/
theorem lowest (b : Std.U64) (some_ : b.val ≠ 0) : ∃ z : Nat, (UScalar.cast .Usize (core.num.U64.trailing_zeros b)).val = z ∧ z < 64 ∧
    b.val.testBit z = true ∧ (∀ j < z, b.val.testBit j = false) ∧
    ∃ c, b - 1#u64 = ok c ∧ Std.U64.wrapping_sub b 1#u64 = c ∧ ∀ j, (b &&& c).val.testBit j = (b.val.testBit j && decide (j ≠ z)) := by
  have w : b.bv ≠ 0#64 := fun h => some_ (by show b.bv.toNat = 0; rw [h]; rfl)
  have small : b.bv.ctz.toNat < 64 := BitVec.lt_def.mp (BitVec.ctz_lt_iff_ne_zero.mpr w)
  have top := BitVec.getLsbD_true_ctz_of_ne_zero (x := b.bv) w
  have low (j) (h : j < b.bv.ctz.toNat) := BitVec.getLsbD_false_of_lt_ctz (x := b.bv) (i := j) h
  refine ⟨b.bv.ctz.toNat,?_,small,top,low,?_⟩
  · rw [UScalar.cast_val_eq]
    have : (core.num.U64.trailing_zeros b).val = b.bv.ctz.toNat := by
      show (b.bv.ctz.setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    rw [this]
    have := UScalarTy.Usize_numBits_eq
    exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with e | e <;> simp [e] <;> omega)
  · obtain ⟨c,run,run',is⟩ := Straight.minus64 b 1#u64 (by scalar_tac)
    refine ⟨c,run,run',fun j => ?_⟩
    rw [UScalar.val_and,Nat.testBit_and,is]
    generalize b.bv.ctz.toNat = z at *
    have top : b.val.testBit z = true := top
    have low : ∀ j < z, b.val.testBit j = false := low
    obtain ⟨q,eq⟩ : 2^z ∣ b.val := by
      refine Nat.dvd_of_mod_eq_zero (Nat.eq_of_testBit_eq fun i => ?_)
      rw [Nat.testBit_mod_two_pow,Nat.zero_testBit]
      by_cases h : i < z <;> simp [h,low]
    have odd : q%2 = 1 := by
      rw [eq,Nat.testBit_two_pow_mul] at top
      simpa [Nat.testBit_zero] using top
    have less : b.val - (1#u64 : Std.U64).val = 2^z*(q-1) + (2^z-1) := by
      have : (1#u64 : Std.U64).val = 1 := rfl
      have pos := Nat.two_pow_pos z
      have : 2^z*(q-1) + 2^z = 2^z*q := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    rw [less,Nat.testBit_two_pow_mul_add _ (by have := Nat.two_pow_pos z; omega)]
    by_cases h : j < z
    · simp [h,low j h]
    · rw [ite_eq_right h,eq,Nat.testBit_two_pow_mul]
      by_cases e : j = z
      · subst e
        have : (q-1)%2 = 0 := by omega
        simp [Nat.testBit_zero,this]
      · obtain ⟨k,hk⟩ : ∃ k, j - z = k+1 := ⟨j-z-1,by omega⟩
        have : (q-1)/2 = q/2 := by omega
        simp [hk,Nat.testBit_succ,this,e]

/-- The set bits of a word, lowest first. -/
def ones (n : Nat) : List Nat := (List.range 64).filter n.testBit

theorem ones_none : ones 0 = [] := by simp [ones]

/-- **The lowest bit comes first,** and the others are those of the word without it. -/
theorem ones_step {b c : Nat} {z : Nat} (small : z < 64) (top : b.testBit z = true) (low : ∀ j < z, b.testBit j = false)
    (less : ∀ j, c.testBit j = (b.testBit j && decide (j ≠ z))) : ones b = z :: ones c := by
  have cut : List.range 64 = List.range z ++ z :: (List.range (63-z)).map (z+1+·) := by
    rw [show 64 = z+(1+(63-z)) by omega,List.range_add,List.range_add]
    simp [Function.comp_def,Nat.add_assoc]
  unfold ones
  rw [cut,List.filter_append,List.filter_append,List.filter_cons_of_pos top,List.filter_cons_of_neg (by simp [less])]
  have front : (List.range z).filter b.testBit = [] := List.filter_eq_nil_iff.mpr fun j m => by simp [low j (List.mem_range.mp m)]
  have front' : (List.range z).filter c.testBit = [] := List.filter_eq_nil_iff.mpr fun j m => by simp [less,low j (List.mem_range.mp m)]
  rw [front,front',List.nil_append,List.nil_append]
  refine congrArg _ (List.filter_congr fun j m => ?_)
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
  rw [less]
  simp [show z+1+k ≠ z by omega]

#print axioms lowest
#print axioms ones_step
end LowestBit
