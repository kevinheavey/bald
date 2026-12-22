import DensePut

/-! Replacement and erasure have the same frame property. Only the
target key can change, and an out-of-window erase does nothing. -/
open Aeneas Aeneas.Std Result alloc.vec dense
namespace Ragged.Dense

variable {T : Type}

theorem unchanged (s : DenseRange T) (k : Std.U64) (x : Option T) (outside : ¬ legal s k) :
    write s k x = s := by
  unfold legal at outside
  unfold write
  split
  · rfl
  · have out : s.entries.val.length ≤ k.val - s.base.val := by omega
    simp [List.set_eq_of_length_le out]

theorem sameDomain (s : DenseRange T) (k : Std.U64) (x : Option T) :
    legal (write s k x) = legal s := by
  funext q
  unfold write
  split
  · rfl
  · simp [legal]

theorem frame (s : DenseRange T) (k : Std.U64) (x : Option T) (inside : legal s k)
    (q : Std.U64) : peek (write s k x) q = if q = k then x else peek s q := by
  have high := not_lt_of_ge inside.1
  have inRange : k.val - s.base.val < s.entries.val.length := by unfold legal at inside; omega
  rw [write,ite_eq_right high]
  by_cases h : q = k
  · subst q
    simp [peek,high,List.getElem?_set_self inRange]
  rw [ite_eq_right h]
  by_cases lo : q.val < s.base.val
  · simp [peek,lo]
  have ne : k.val - s.base.val ≠ q.val - s.base.val := by
    intro eq
    apply h
    exact UScalar.eq_of_val_eq (by omega)
  simp [peek,lo,List.getElem?_set_ne ne]

theorem erase (s : DenseRange T) (k q : Std.U64) :
    peek (write s k none) q = if q = k then none else peek s q := by
  by_cases h : legal s k
  · exact frame s k none h q
  rw [unchanged s k none h]
  split
  · subst q
    exact miss s k h
  · rfl

#print axioms unchanged
#print axioms sameDomain
#print axioms frame
#print axioms erase
end Ragged.Dense
