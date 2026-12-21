import KindBudget

/-! Finite diagnostic streams are exact even when the length or the
limit is usize::MAX. The notice replaces the first hidden line. -/
open Aeneas Aeneas.Std Result kind kind.policy_input
open core.iter.traits.iterator alloc.vec
namespace Wasm.Kind.Budget

def trim (xs : List Str) (n : Nat) :=
  xs.take n ++ if n < xs.length then [stop] else []

theorem more (x : Str) (xs : List Str) (n : Nat) :
    trim (x::xs) (n+1) = x :: trim xs n := by
  simp [trim]

variable {I : Type} {it : Iterator I Str} {v : I} {xs : List Str}

theorem prefixLines (h : it.Yields v xs) (i n b : Std.Usize)
    (room : xs.length + i.val ≤ Std.Usize.max) (limit : i.val ≤ b.val)
    (left : n.val + i.val = min Std.Usize.max (b.val+1)) :
    (adapter it).Yields (frame v i n b) (trim xs (b.val - i.val)) := by
  induction h generalizing i n with
  | @nil v t done =>
    simp only [trim,List.take_nil,List.length_nil,Nat.not_lt_zero,ite_false,List.append_nil]
    by_cases zero : n.val = 0
    · exact .nil (stopped it v i n b zero)
    obtain ⟨k,sub,_⟩ := returned (Std.Usize.sub_spec (x := n) (y := 1#usize) (by simp;omega))
    exact .nil (exhausted it v t i n b k (by omega) sub done)
  | @cons v t x xs read rest ih =>
    rw [List.length_cons] at room
    obtain ⟨k,sub,diff⟩ := returned (Std.Usize.sub_spec (x := n) (y := 1#usize) (by simp;omega))
    obtain ⟨j,add,sum⟩ := returned (Std.Usize.add_spec (x := i) (y := 1#usize) (by simp;omega))
    simp at sum diff
    have next := line it v t i n b j k x (by omega) sub add read
    by_cases last : i = b
    · subst i
      simp only [trim,Nat.sub_self,List.take_zero,List.length_cons,Nat.zero_lt_succ,ite_true,
        List.nil_append]
      simp only [ite_true] at next
      exact .cons next (.nil (stopped it t j k b (by omega)))
    have ne : i.val ≠ b.val := fun eq => last (UScalar.eq_of_val_eq eq)
    rw [show b.val - i.val = (b.val - j.val) + 1 by omega, more]
    rw [ite_eq_right last] at next
    exact .cons next (ih j k (by omega) (by omega) (by omega))

#print axioms prefixLines
end Wasm.Kind.Budget
