import MarkHot
import MarkLow

/-! One sparse iteration emits the first live column. The remaining
word has exactly the tail of the original list of set bits. -/
open Aeneas Aeneas.Std
namespace Wasm.Marks

def first (w : Word) := w.ctz.toNat
def clear (w : Word) := w &&& (w - 1)

theorem picked {w : Word} (nz : w ≠ 0) : first w ∈ hot w := by
  have on : w.getLsbD (first w) = true :=
    BitVec.getLsbD_true_ctz_of_ne_zero nz
  refine (mem w _).mpr ⟨?_,on⟩
  by_contra! h
  have off : w.getLsbD (first w) = false := BitVec.getLsbD_of_ge _ _ h
  simp [on] at off

theorem before {w : Word} {i : Nat} (on : w.getLsbD i = true) :
    first w ≤ i := by
  by_contra! small
  have off : w.getLsbD i = false := BitVec.getLsbD_false_of_lt_ctz small
  simp [on] at off

theorem remaining {w : Word} (nz : w ≠ 0) (i : Nat) :
    i ∈ hot (clear w) ↔ i ∈ hot w ∧ first w < i := by
  have pos : 0 < w.toNat := Nat.pos_of_ne_zero (fun h => nz (BitVec.eq_of_toNat_eq h))
  have one : (1 : Word) ≤ w := by
    rw [BitVec.le_def]
    simp; omega
  have lower : (∃ j < i, w.toNat.testBit j = true) ↔ first w < i := by
    constructor
    · rintro ⟨j,lt,on⟩
      exact Nat.lt_of_le_of_lt (before on) lt
    · exact fun h => ⟨first w,h,((mem w _).mp (picked nz)).2⟩
  simp only [mem,clear,BitVec.getLsbD_and,Bool.and_eq_true]
  simp only [BitVec.getLsbD,
    BitVec.toNat_sub_of_le one,show (1 : Word).toNat = 1 by rfl,retain,lower,and_assoc]

theorem peel {w : Word} (nz : w ≠ 0) :
    hot w = first w :: hot (clear w) := by
  have sorted : (first w :: hot (clear w)).Pairwise (· < ·) := by
    rw [List.pairwise_cons]
    exact ⟨fun i h => ((remaining nz i).mp h).2,increasing _⟩
  apply (increasing w).eq_of_mem_iff sorted
  intro i
  rw [List.mem_cons,remaining nz]
  constructor
  · intro h
    have := before ((mem _ _).mp h).2
    exact (Nat.eq_or_lt_of_le this).imp Eq.symm (And.intro h)
  · rintro (rfl | h)
    · exact picked nz
    · exact h.1

theorem scalarFirst (w : Std.U64) (nz : w.bv ≠ 0) :
    (UScalar.cast .Usize (core.num.U64.trailing_zeros w)).val = first w.bv := by
  have small : first w.bv < 64 := ((mem _ _).mp (picked nz)).1
  have lim : first w.bv < Usize.size := by scalar_tac
  simp [Usize.size,Usize.numBits] at lim
  simp [core.num.U64.trailing_zeros,UScalar.val,BitVec.toNat_setWidth]
  change first w.bv % 4294967296 % 2 ^ System.Platform.numBits = first w.bv
  rw [Nat.mod_eq_of_lt (show first w.bv < 4294967296 by omega),Nat.mod_eq_of_lt lim]

#print axioms picked
#print axioms before
#print axioms remaining
#print axioms peel
#print axioms scalarFirst
end Wasm.Marks
