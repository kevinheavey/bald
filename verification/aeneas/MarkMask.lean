import MarkHot

/-! The dense fast path includes every valid column, even when the
last word has a width that is not a power of two. -/
open Aeneas Aeneas.Std
namespace Wasm.Marks

def mask (width : Nat) : Word := BitVec.allOnes 64 >>> (64-width)

theorem interval (width : Nat) (bound : width ≤ 64) :
    hot (mask width) = List.range width := by
  apply (increasing _).eq_of_mem_iff List.pairwise_lt_range
  intro i
  rw [mem,mask,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_allOnes,decide_eq_true_eq,List.mem_range]
  omega

theorem offset (start width : Nat) (bound : width ≤ 64) :
    (hot (mask width)).map (start + ·) = List.range' start width := by
  rw [interval width bound]
  simp [List.range_eq_range',List.map_add_range']

def single (i : Nat) : Word := 1#64 <<< i

theorem bit (i j : Nat) (small : i < 64) :
    (single i).getLsbD j = true ↔ j = i := by
  rw [single,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

theorem fires (w : Word) (i : Nat) (small : i < 64) :
    w &&& single i ≠ 0 ↔ w.getLsbD i = true := by
  constructor
  · intro nz
    by_contra! off
    apply nz
    apply BitVec.eq_of_getLsbD_eq
    intro j lt
    by_cases h : i = j
    · subst j
      simp [off]
    · have zero : (single i).getLsbD j = false := by
        simpa using mt (bit i j small).mp (Ne.symm h)
      rw [BitVec.getLsbD_and,zero]
      simp
  · intro on clear
    have test := congrArg (fun x : Word => x.getLsbD i) clear
    have set := (bit i i small).mpr rfl
    simp only [BitVec.getLsbD_and,set,on] at test
    simp at test

theorem mark (w : Word) (i j : Nat) (small : i < 64) :
    (w ||| single i).getLsbD j = true ↔ w.getLsbD j = true ∨ j = i := by
  rw [BitVec.getLsbD_or,Bool.or_eq_true,bit i j small]

#print axioms bit
#print axioms interval
#print axioms offset
#print axioms fires
#print axioms mark
end Wasm.Marks
