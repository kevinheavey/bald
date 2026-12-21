import Aeneas

/-! The output slot is the number of smaller ranks in the complete
input, plus the number of equal ranks already seen. Neither the segment
offset nor an unstable comparison enters this definition. -/
open Aeneas Aeneas.Std
namespace Wasm.Stable

abbrev Seg := Std.U8 × Std.Usize
def key (s : Seg) := s.1.val
def valid (xs : List Seg) := ∀ x ∈ xs, key x < 5
def below (xs : List Seg) (r : Nat) := (xs.filter fun x => decide (key x < r)).length
def same (xs : List Seg) (r : Nat) := (xs.filter fun x => decide (key x = r)).length

def cursor (xs seen : List Seg) (r : Nat) := below xs r + same seen r

def position (xs : List Seg) (i : Nat) (x : Seg) :=
  cursor xs (xs.take i) (key x)

@[simp] theorem below_append (xs ys : List Seg) (r : Nat) :
    below (xs ++ ys) r = below xs r + below ys r := by simp [below]

@[simp] theorem same_append (xs ys : List Seg) (r : Nat) :
    same (xs ++ ys) r = same xs r + same ys r := by simp [same]

@[simp] theorem same_one (x : Seg) (r : Nat) :
    same [x] r = if key x = r then 1 else 0 := by
  by_cases eq : key x = r <;> simp [same,eq]

theorem next (xs : List Seg) (r : Nat) : below xs (r+1) = below xs r + same xs r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold below same at *
    simp only [List.filter_cons,decide_eq_true_eq]
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem bounded (xs : List Seg) (r : Nat) :
    below xs r ≤ xs.length ∧ same xs r ≤ xs.length :=
  ⟨List.length_filter_le _ _,List.length_filter_le _ _⟩

theorem climbing (xs : List Seg) : Monotone (below xs) :=
  monotone_nat_of_le_succ (fun n => by rw [next]; omega)

theorem interval (l r : List Seg) (x : Seg) :
    let xs := l ++ x :: r
    below xs (key x) ≤ cursor xs l (key x) ∧
      cursor xs l (key x) < below xs (key x+1) := by
  dsimp only
  rw [next,cursor]
  have more : same (l ++ x :: r) (key x) = same l (key x) + (same r (key x)+1) := by
    rw [same_append]
    simp [same]
  omega

theorem inside (l r : List Seg) (x : Seg) :
    cursor (l ++ x :: r) l (key x) < (l ++ x :: r).length :=
  (interval l r x).2.trans_le (bounded _ _).1

theorem pieces {l : List Seg} {i : Nat} {x : Seg} (atI : l[i]? = some x) :
    l = l.take i ++ x :: l.drop (i+1) := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp atI
  rw [← List.drop_eq_getElem_cons h,List.take_append_drop]

theorem before {l : List Seg} {i : Nat} {x : Seg} (atI : l[i]? = some x) :
    same (l.take i) (key x) < same l (key x) := by
  conv => rhs; rw [pieces atI,same_append]
  have hit : 0 < same (x :: l.drop (i+1)) (key x) := by simp [same]
  omega

#print axioms next
#print axioms bounded
#print axioms climbing
#print axioms interval
#print axioms inside
#print axioms pieces
#print axioms before
end Wasm.Stable
