import Aeneas
import Mathlib.Data.List.Sort

/-! Read a bitmap word in increasing bit order. The cardinality comes
from the same population-count primitive used by the constructor. -/
open Aeneas Aeneas.Std
namespace Wasm.Marks

abbrev Word := BitVec 64

def hot (w : Word) : List Nat := (List.range 64).filter w.getLsbD

theorem mem (w : Word) (i : Nat) :
    i ∈ hot w ↔ i < 64 ∧ w.getLsbD i = true := by simp [hot]

theorem increasing (w : Word) : (hot w).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem capacity (w : Word) : (hot w).length ≤ 64 := by
  simpa [hot] using List.length_filter_le w.getLsbD (List.range 64)

@[simp] theorem cold : hot 0 = [] := by
  simp [hot]

private theorem population (w : Word) (n acc : Nat) :
    w.cpopNatRec n acc = ((List.range n).filter w.getLsbD).length + acc := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [BitVec.cpopNatRec_succ,ih,List.range_succ,List.filter_append,List.length_append]
    cases h : w.getLsbD n <;> simp [h]; omega

theorem ones (w : Word) : w.cpop.toNat = (hot w).length := by
  rw [BitVec.toNat_cpop,population,Nat.add_zero]
  rfl

theorem scalarOnes (w : Std.U64) :
    (UScalar.cast .Usize (core.num.U64.count_ones w)).val = (hot w.bv).length := by
  have small := capacity w.bv
  have lim : (hot w.bv).length < Usize.size := by scalar_tac
  simp [Usize.size,Usize.numBits] at lim
  simp [core.num.U64.count_ones,UScalar.val,BitVec.toNat_setWidth,ones]
  rw [Nat.mod_eq_of_lt (show (hot w.bv).length < 4294967296 by omega),Nat.mod_eq_of_lt lim]

#print axioms mem
#print axioms capacity
#print axioms cold
#print axioms increasing
#print axioms ones
#print axioms scalarOnes
end Wasm.Marks
