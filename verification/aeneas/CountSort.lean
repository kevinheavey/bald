import Mathlib.Tactic

/-! Sorting by a small number: how many are below each number says where those with it start, and each goes to the next free place. -/
namespace CountSort
variable {α : Type} (f : α → Nat)

/-- How many are below `k`. -/
def below (l : List α) (k : Nat) : Nat := l.countP fun x => decide (f x < k)

/-- Those that have `k`. -/
def having (l : List α) (k : Nat) : List α := l.filter fun x => decide (f x = k)

theorem below_succ (l : List α) (k : Nat) : below f l (k+1) = below f l k + (having f l k).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [below,having,List.countP_cons,List.filter_cons] at ih ⊢
    rw [ih]
    rcases Nat.lt_trichotomy (f x) k with a | a | a
    · simp [a,Nat.ne_of_lt a,show f x < k+1 by omega]; omega
    · simp [a]; omega
    · simp [show ¬f x < k by omega,Nat.ne_of_gt a,show ¬f x < k+1 by omega]

theorem below_mono (l : List α) {j k : Nat} (h : j ≤ k) : below f l j ≤ below f l k :=
  List.countP_mono_left fun x _ => by simp only [decide_eq_true_eq]; omega

theorem below_le (l : List α) (k : Nat) : below f l k ≤ l.length := List.countP_le_length

theorem having_append (l r : List α) (k : Nat) : having f (l ++ r) k = having f l k ++ having f r k := List.filter_append ..

/-- Where the next one with `k` goes, after `seen`. -/
def free (l seen : List α) (k : Nat) : Nat := below f l k + (having f seen k).length

/-- `out` has all of `seen` where they go. -/
def Placed (l seen out : List α) : Prop :=
  out.length = l.length ∧ ∀ k j, j < (having f seen k).length → out[below f l k + j]? = (having f seen k)[j]?

theorem Placed.free_lt {l seen rest : List α} {x : α} (cut : l = seen ++ x :: rest) : free f l seen (f x) < below f l (f x + 1) := by
  have : (having f l (f x)).length = (having f seen (f x)).length + ((having f rest (f x)).length + 1) := by
    rw [cut,having_append]; simp [having]
  rw [below_succ,free,this]
  omega

theorem Placed.step {l seen rest out : List α} {x : α} (h : Placed f l seen out) (cut : l = seen ++ x :: rest) :
    Placed f l (seen ++ [x]) (out.set (free f l seen (f x)) x) ∧ ∀ k, free f l (seen ++ [x]) k = if k = f x then free f l seen k + 1 else free f l seen k := by
  have lt := Placed.free_lt f cut
  have size : ∀ k, (having f seen k).length ≤ (having f l k).length := fun k => by rw [cut,having_append]; simp
  refine ⟨⟨by simp [h.1],fun k j less => ?_⟩,fun k => ?_⟩
  · have here : free f l seen (f x) < out.length := by rw [h.1]; exact Nat.lt_of_lt_of_le lt (below_le f l _)
    rw [having_append] at less ⊢
    by_cases is : k = f x
    · subst is
      have one : having f [x] (f x) = [x] := by simp [having]
      rw [one] at less ⊢
      by_cases old : j < (having f seen (f x)).length
      · rw [List.getElem?_set_ne (by unfold free; omega),h.2 _ _ old,List.getElem?_append_left old]
      · have : j = (having f seen (f x)).length := by simp at less; omega
        subst this
        rw [show below f l (f x) + (having f seen (f x)).length = free f l seen (f x) from rfl,List.getElem?_set_self here]
        simp
    · have none_ : having f [x] k = [] := by simp [having,Ne.symm is]
      rw [none_,List.append_nil] at less ⊢
      have top := below_succ f l k
      have := size k
      rw [List.getElem?_set_ne,h.2 _ _ less]
      intro same
      have base : below f l (f x) ≤ free f l seen (f x) := Nat.le_add_right ..
      rcases Nat.lt_or_gt_of_ne is with a | a
      · have := below_mono f l (show k+1 ≤ f x from a); omega
      · have := below_mono f l (show f x + 1 ≤ k from a); omega
  · unfold free
    rw [having_append]
    split
    · rename_i is; subst is; simp [having]; omega
    · rename_i no; simp [having,Ne.symm no]

/-- At the end those with each number are together, in their order. -/
theorem Placed.all {l out : List α} (h : Placed f l l out) (k : Nat) : (out.drop (below f l k)).take (having f l k).length = having f l k := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take]
  split
  · rename_i less; rw [List.getElem?_drop,h.2 k j less]
  · rename_i no; rw [List.getElem?_eq_none (by omega)]

theorem Placed.start {l out : List α} (h : out.length = l.length) : Placed f l [] out := ⟨h,fun k j less => by simp [having] at less⟩

/-- Counting each number one place on, and then adding up, counts what is below. -/
theorem sums {n : Nat} {l : List α} {c s : Nat → Nat} (first : c 0 = 0) (count : ∀ k, k+1 < n → c (k+1) = (having f l k).length)
    (zero : s 0 = c 0) (sum : ∀ k, k+1 < n → s (k+1) = c (k+1) + s k) : ∀ k, k < n → s k = below f l k := by
  intro k
  induction k with
  | zero => intro _; rw [zero,first]; simp [below]
  | succ k ih => intro lt; rw [sum k lt,count k lt,ih (by omega),below_succ]; omega

end CountSort
