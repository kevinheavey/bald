import KindPrefix

/-! The CLI limit is global. A zero budget means unlimited, exactly
as many lines as the limit need no notice, and a hidden suffix incurs
precisely one notice. -/
open Aeneas Aeneas.Std Result kind kind.policy_input
open core.iter.traits.iterator alloc.vec
namespace Wasm.Kind.Budget

def printed (xs : List Str) (k : Nat) :=
  if 0 < k ∧ k < xs.length then xs.take k ++ [stop] else xs

theorem print_eq (xs : List Str) (b : Std.Usize) (bound : xs.length ≤ Std.Usize.max) :
    trim xs (level b).val = printed xs b.val := by
  by_cases zero : b = 0#usize
  · subst b
    simp [trim,level,printed,core.num.Usize.MAX,not_lt.mpr bound,List.take_of_length_le bound]
  have pos : 0 < b.val := by scalar_tac
  by_cases more : b.val < xs.length
  · simp [trim,level,printed,zero,pos,more]
  simp [trim,level,printed,zero,more,List.take_of_length_le (not_lt.mp more)]

theorem small (xs : List Str) (n : Nat) :
    (printed xs n).length ≤ xs.length := by
  unfold printed
  split <;> simp
  omega

theorem limit {I : Type} (it : Iterator I Str) (v : I) (xs : List Str) (b : Std.Usize)
    (size : xs.length ≤ Std.Usize.max) (run : it.Yields v xs)
    (enum : it.enumerate v = ok ⟨v,0#usize⟩) :
    ∃ s, policy_input.limit_errors (core.convert.FromSame Str) it v b = ok s ∧
      (adapter it).Yields s (printed xs b.val) := by
  have delivered := prefixLines run 0#usize (capacity (level b)) (level b)
    (by simpa) (by simp) (by simp [capacityVal])
  simp only [UScalar.ofNatCore_val_eq,Nat.sub_zero,print_eq xs b size] at delivered
  exact ⟨_,beginAt it v b enum,delivered⟩

abbrev input := IteratorVecIntoIter Str

theorem collect (v : Vec Str) (b : Std.Usize) :
    ∃ w, limited v b = ok w ∧ w.val = printed v.val b.val := by
  obtain ⟨s,beginStep,yields⟩ := limit input v v.val b v.property (Iterator.Yields.ofVec v) rfl
  obtain ⟨w,run,eq⟩ := yields.collect ((small v.val b.val).trans v.property)
  refine ⟨w,?_,eq⟩
  let t : into_iter.IntoIter Str := v
  have step : IntoIteratorVec.into_iter v = ok t := rfl
  simp only [limited,step,bind_ok]
  rw [beginStep,bind_ok]
  exact run

theorem phases (numbers interfaces : List Str) (b : Std.Usize)
    (room : numbers.length + interfaces.length ≤ Std.Usize.max) :
    ∃ w, limited (Vec.from (numbers ++ interfaces) (by simpa)) b = ok w ∧
      w.val = (if 0 < b.val ∧ b.val < numbers.length + interfaces.length then
        numbers.take b.val ++ interfaces.take (b.val - numbers.length) ++ [stop]
        else numbers ++ interfaces) := by
  obtain ⟨w,h,e⟩ := collect (Vec.from (numbers ++ interfaces) (by simpa)) b
  exact ⟨w,h,by rw [e,Vec.from_val,printed,List.length_append,List.take_append]⟩

#print axioms print_eq
#print axioms limit
#print axioms collect
#print axioms phases
end Wasm.Kind.Budget
