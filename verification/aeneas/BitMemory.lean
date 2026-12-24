import Straight
/-! Numbers in a vector of 64-bit words, one bit for each. -/
open Aeneas Aeneas.Std Result
namespace BitMemory

/-- Number `k` is marked. -/
def bit (v : List Std.U64) (k : Nat) : Bool := (v[k/64]?).any (·.bv.getLsbD (k%64))

theorem shifted (i : Std.Usize) (h : i.val < 64) : (1#u64 : Std.U64) <<< i = ok ⟨BitVec.twoPow 64 i.val⟩ := by
  change UScalar.shiftLeft_UScalar 1#u64 i = _
  have : i.val < UScalarTy.U64.numBits := h
  simp only [UScalar.shiftLeft_UScalar,UScalar.shiftLeft,this,ite_true]
  refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).2 ?_)
  change (1#64 : BitVec 64) <<< i.val = _
  exact (BitVec.twoPow_eq 64 i.val).symm

/-- The same without overflow checks. -/
theorem wrapped (i : Std.Usize) (h : i.val < 64) : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 i) = ⟨BitVec.twoPow 64 i.val⟩ := by
  refine (UScalar.eq_equiv_bv_eq _ _).2 ?_
  change (1#64 : BitVec 64).shiftLeft ((UScalar.cast .U32 i : Std.U32).val % 64) = _
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (Nat.lt_trans h (by decide)),Nat.mod_eq_of_lt h]
  exact (BitVec.twoPow_eq 64 i.val).symm

theorem tested (w : Std.U64) (k : Nat) (h : k < 64) : (w &&& (⟨BitVec.twoPow 64 k⟩ : Std.U64) = 0#u64) ↔ w.bv.getLsbD k = false := by
  rw [UScalar.eq_equiv_bv_eq]
  change w.bv &&& BitVec.twoPow 64 k = 0#64 ↔ _
  have both (j : Nat) : (w.bv &&& BitVec.twoPow 64 k).getLsbD j = (w.bv.getLsbD j && decide (k = j)) := by
    rw [BitVec.getLsbD_and,BitVec.getLsbD_twoPow]; simp only [h,decide_true,Bool.true_and]
  constructor
  · intro e
    have := both k
    rw [e,BitVec.getLsbD_zero] at this
    simpa using this.symm
  · intro off
    apply BitVec.eq_of_getLsbD_eq
    intro j lt
    rw [both,BitVec.getLsbD_zero]
    by_cases e : k = j
    · subst e; simp [off]
    · simp [e]

/-- Marking a number changes no other. -/
theorem marks {v : List Std.U64} {k : Nat} {w : Std.U64} (here : v[k/64]? = some w) (j : Nat) :
    bit (v.set (k/64) (w ||| (⟨BitVec.twoPow 64 (k%64)⟩ : Std.U64))) j = (bit v j || decide (j = k)) := by
  have inside := (List.getElem?_eq_some_iff.1 here).1
  have or_ (n : Nat) : (w ||| (⟨BitVec.twoPow 64 (k%64)⟩ : Std.U64)).bv.getLsbD n = (w.bv.getLsbD n || (BitVec.twoPow 64 (k%64)).getLsbD n) := by
    change (w.bv ||| BitVec.twoPow 64 (k%64)).getLsbD n = _
    exact BitVec.getLsbD_or
  unfold bit
  by_cases same : k/64 = j/64
  · rw [← same,List.getElem?_set_self inside,here]
    simp only [Option.any_some,or_,BitVec.getLsbD_twoPow]
    congr 1
    have : k % 64 < 64 := Nat.mod_lt _ (by decide)
    simp only [this,decide_true,Bool.true_and,decide_eq_decide]
    omega
  · rw [List.getElem?_set_ne same]
    have : j ≠ k := fun e => same (e ▸ rfl)
    simp [this]

theorem empty (n k : Nat) : bit (List.replicate n 0#u64) k = false := by
  unfold bit
  rw [List.getElem?_replicate]
  split
  · simp only [Option.any_some]
    exact BitVec.getLsbD_zero
  · rfl

end BitMemory
