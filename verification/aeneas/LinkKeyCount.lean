import LinkKeyWord

/-! The population of a word and the rank within it count presence
bytes in the original order, before any bit packing. -/
open Aeneas Aeneas.Std Wasm.Marks
namespace LinkReference.Keys

def pop (bs : List Bool) : Nat := (bs.filter id).length

@[simp] theorem pop_nil : pop [] = 0 := rfl

@[simp] theorem pop_append (left bs : List Bool) : pop (left ++ bs) = pop left + pop bs := by
  simp [pop]

theorem pop_take (xs : List Bool) (i : Nat) : pop (xs.take i) ≤ pop xs := by
  have sum := pop_append (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at sum
  omega

theorem pop_indices (xs : List Bool) (n : Nat) :
    ((List.range n).filter (fun i => xs.getD i false)).length = pop (xs.take n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : n < xs.length
    · rw [List.take_succ_eq_append_getElem h,pop_append]
      simp [List.getD_eq_getElem?_getD,h,pop,List.filter_cons]
      split <;> rfl
    · have le := Nat.le_of_not_lt h
      rw [List.take_of_length_le le,List.take_of_length_le (le.trans (Nat.le_succ _))]
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none le]

def bitmap (g : Group) : Std.U64 := ⟨packed (flags g)⟩

theorem expanded (g : Group) :
    hot (bitmap g).bv = (List.range 64).filter (fun i => (flags g).getD i false) := by
  apply List.filter_congr
  intro i h
  exact bit_of_packed (flags g) i (List.mem_range.mp h)

theorem population (g : Group) :
    (core.num.U64.count_ones (bitmap g)).val = pop (flags g) := by
  rw [counted,expanded,pop_indices,List.take_of_length_le (flags_length g).le]

theorem prior_eq (g : Group) {n : Nat} (small : n < 64) :
    prior (bitmap g) n = pop ((flags g).take n) := by
  have range : (List.range 64).filter (· < n) = List.range n := by
    apply (List.pairwise_lt_range.filter _).eq_of_mem_iff List.pairwise_lt_range
    intro i
    simp
    omega
  rw [prior,expanded,← pop_indices,← range,List.filter_filter,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro i _
  exact Bool.and_comm ..

def cells (rows : List Group) : List Bool := rows.flatMap flags

theorem cell_length (rows : List Group) : (cells rows).length = rows.length * 64 := by
  induction rows with
  | nil => rfl
  | cons g gs ih =>
    change (flags g ++ cells gs).length = _
    rw [List.length_append,flags_length,ih,List.length_cons]
    omega

def start (seed : Nat) (rows : List Group) (i : Nat) : Nat :=
  seed + pop (cells (rows.take i))

theorem start_le (seed : Nat) (rows : List Group) (i : Nat) :
    start seed rows i ≤ seed + pop (cells rows) := by
  have split : cells rows = cells (rows.take i) ++ cells (rows.drop i) := by
    rw [cells,cells,cells,← List.flatMap_append,List.take_append_drop]
  rw [start,split,pop_append]
  omega

theorem step (seed : Nat) (rows : List Group) {i : Nat} (inside : i < rows.length) :
    start seed rows (i+1) = start seed rows i + pop (flags rows[i]) := by
  rw [start,start,List.take_succ_eq_append_getElem inside]
  simp only [cells,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,pop_append,add_assoc]

end LinkReference.Keys
