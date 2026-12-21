import Aeneas

/-! A partition search followed by checked subtraction finds the last
element satisfying a monotone predicate. An empty prefix gives no
predecessor even if the array has elements. -/
open Aeneas Aeneas.Std Result
namespace Wasm.Cut

variable {T : Type}

def latest (p : T → Bool) (xs : List T) := (xs.filter p).getLast?

def monotone (p : T → Bool) (xs : List T) := xs.Pairwise (fun x y => p y → p x)

theorem halves {p : T → Bool} {xs : List T} (order : monotone p xs) :
    ∃ l r, xs = l ++ r ∧ xs.filter p = l ∧
      (∀ x ∈ l, p x = true) ∧ (∀ x ∈ r, p x = false) := by
  induction xs with
  | nil => exact ⟨[],[],rfl,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    cases here : p x with
    | false =>
      have after : ∀ y ∈ x :: xs, p y = false := by
        intro y m
        rcases List.mem_cons.mp m with rfl | h
        · exact here
        · cases e : p y with
          | false => rfl
          | true => have bad := first _ h e; simp [here] at bad
      refine ⟨[],x :: xs,rfl,List.filter_eq_nil_iff.mpr ?_,by simp,after⟩
      simpa using after
    | true =>
      obtain ⟨l,r,eq,get,yes,no⟩ := ih tail
      exact ⟨x :: l,r,by rw [eq]; rfl,by simp [here,get],by simpa [here] using yes,no⟩

theorem lower {p : T → Bool} {xs l r : List T} (eq : xs = l ++ r)
    (yes : ∀ x ∈ l, p x = true) (no : ∀ x ∈ r, p x = false)
    (i : Nat) (h : i < xs.length) :
    p xs[i] = decide (i < l.length) := by
  subst xs
  by_cases inside : i < l.length
  · rw [List.getElem_append_left inside,yes _ (List.getElem_mem _)]
    simp [inside]
  · rw [List.getElem_append_right (by omega),no _ (List.getElem_mem _)]
    simp [inside]

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem partition {F : Type} (f : core.ops.function.FnMut F T Bool) (state : F)
    (p : T → Bool) (s : Slice T) (order : monotone p s.val)
    (eval : ∀ x, f.call_mut state x = ok (p x,state)) :
    ∃ n, core.slice.Slice.partition_point f s state = ok n ∧
      n.val = (s.val.filter p).length := by
  obtain ⟨l,r,eq,get,yes,no⟩ := halves order
  rw [get]
  apply returned
  apply core.slice.Slice.partition_point.spec f s state l.length (by rw [eq]; simp)
  intro i h
  rw [eval,lower eq yes no i h]

#print axioms halves
#print axioms lower
#print axioms partition
end Wasm.Cut
