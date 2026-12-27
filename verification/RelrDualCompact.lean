/-!
Unbounded compaction of the relative prefix of .rela.dyn. A sparse
write is a position and an entire record. The source is an immutable
snapshot, so donated rows are read at their old offsets. Neither values
nor addresses of different rows are required to be distinct here.
-/
namespace Relr.Dual.Compact

section Lists
variable {α : Type} (gone : α → Bool)

def survivors (xs : List α) := xs.filter fun r => !gone r

def holes : Nat → List α → List Nat
  | _, [] => []
  | i, x :: xs =>
    let tail := holes (i+1) xs
    if gone x then i :: tail else tail

/-- Distribute records into successive holes, extending at the end.
Callers prove there is always a row to fill a hole in the live prefix. -/
def scatter : Nat → List α → List α → List (Nat × α)
  | _, [], [] => []
  | i, [], y :: ys => (i,y) :: scatter (i+1) [] ys
  | i, x :: xs, supply =>
    if gone x then
      match supply with
      | [] => []
      | y :: ys => (i,y) :: scatter (i+1) xs ys
    else scatter (i+1) xs supply

def dense : List α → List α → List α
  | [], ys => ys
  | x :: xs, supply =>
    if gone x then
      match supply with
      | [] => []
      | y :: ys => y :: dense xs ys
    else x :: dense xs supply

def split (old coming : List α) := (survivors gone old).length + coming.length
def front (old coming : List α) := old.take (split gone old coming)
def donors (old coming : List α) :=
  (survivors gone (old.drop (split gone old coming))).reverse
def replacements (old coming : List α) := coming ++ donors gone old coming
def sparse (old coming : List α) := scatter gone 0 (front gone old coming) (replacements gone old coming)
def compact (old coming : List α) := dense gone (front gone old coming) (replacements gone old coming)

theorem holes_length (xs : List α) (i : Nat) :
    (holes gone i xs).length + (survivors gone xs).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have h := ih (i+1)
    cases hg : gone x <;> simp [holes, survivors, hg] at h ⊢
    · exact congrArg Nat.succ h
    · rw [Nat.succ_add, h]

private theorem keeps (xs : List α) (n : Nat) :
    survivors gone (xs.take n) ++ survivors gone (xs.drop n) = survivors gone xs := by
  simp only [survivors, ← List.filter_append, List.take_append_drop]

theorem balance (old coming : List α) :
    (survivors gone (front gone old coming)).length + (replacements gone old coming).length =
      split gone old coming := by
  have h := congrArg List.length (keeps gone old (split gone old coming))
  rw [List.length_append] at h
  simp only [front, replacements, donors, List.length_append, List.length_reverse]
  rw [Nat.add_comm coming.length, ← Nat.add_assoc, h, split]

private theorem enough (old coming : List α) :
    (front gone old coming).length ≤
      (survivors gone (front gone old coming)).length + (replacements gone old coming).length := by
  rw [balance, front, List.length_take]
  exact Nat.min_le_left _ _

/-- The closing suffix supplies exactly the unfilled holes still in
range. Every incoming record fits into the live prefix or the extension.
In particular the suffix can never supply a row for the extension. -/
theorem hole_balance (old coming : List α) :
    let n := split gone old coming
    let lost := (holes gone 0 old).length
    let openSlots := (holes gone 0 (front gone old coming)).length
    n = old.length - lost + coming.length ∧
    openSlots + (n - old.length) = coming.length + (donors gone old coming).length ∧
    min lost coming.length ≤ openSlots ∧
    (donors gone old coming).length = openSlots - min lost coming.length := by
  have total := holes_length gone old 0
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [← total, Nat.add_sub_cancel_left, split]
  rw [Nat.add_comm] at total
  rcases Nat.le_total old.length (split gone old coming) with ge | le
  · -- The entire list is in front, so there are no donors.
    have lost_le : (holes gone 0 old).length ≤ coming.length := by
      rw [← total, split] at ge
      exact Nat.le_of_add_le_add_left ge
    have full : front gone old coming = old := List.take_of_length_le ge
    have empty : donors gone old coming = [] := by
      simp [donors, List.drop_eq_nil_of_le ge, survivors]
    rw [full, empty, List.length_nil, Nat.min_eq_left lost_le, Nat.sub_self]
    refine ⟨?_, Nat.le_refl _, rfl⟩
    rw [split, ← total, Nat.add_sub_add_left, Nat.add_sub_of_le lost_le, Nat.add_zero]
  · -- Every replacement fills a hole in the prefix.
    have coming_le : coming.length ≤ (holes gone 0 old).length := by
      rw [← total, split] at le
      exact Nat.le_of_add_le_add_left le
    have slots := holes_length gone (front gone old coming) 0
    rw [Nat.add_comm, show (front gone old coming).length = split gone old coming by
      rw [front, List.length_take, Nat.min_eq_left le]] at slots
    have h := balance gone old coming
    rw [replacements, List.length_append] at h
    have fill := Nat.add_left_cancel (slots.trans h.symm)
    rw [Nat.sub_eq_zero_of_le le, Nat.add_zero, Nat.min_eq_right coming_le, fill,
      Nat.add_sub_cancel_left]
    exact ⟨rfl, Nat.le_add_right _ _, rfl⟩

private theorem scatter_exact (xs supply : List α) (i : Nat)
    (ok : xs.length ≤ (survivors gone xs).length + supply.length) :
    let n := (survivors gone xs).length + supply.length
    let out := scatter gone i xs supply
    out.map Prod.fst = holes gone i xs ++ List.range' (i+xs.length) (n-xs.length) ∧
    out.map Prod.snd = supply ∧
    (dense gone xs supply).Perm (survivors gone xs ++ supply) := by
  induction xs generalizing supply i with
  | nil =>
    clear ok
    simp only [survivors, List.filter_nil, List.length_nil, holes, List.nil_append,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, dense]
    induction supply generalizing i with
    | nil => simp [scatter]
    | cons y ys ih =>
      obtain ⟨positions, values, _⟩ := ih (i+1)
      simp [scatter, List.range'_succ, positions, values]
  | cons x xs ih =>
    cases hx : gone x with
    | true =>
      have skip : survivors gone (x :: xs) = survivors gone xs := by simp [survivors, hx]
      rw [skip, List.length_cons] at ok
      cases supply with
      | nil =>
        have bound : (survivors gone xs).length ≤ xs.length := List.length_filter_le _ _
        exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans ok bound))
      | cons y ys =>
        rw [List.length_cons] at ok
        obtain ⟨positions, values, perm⟩ := ih ys (i+1) (Nat.le_of_succ_le_succ ok)
        simp only [skip, dense, scatter, holes, hx, ite_true, List.map_cons, List.cons_append,
          positions, values, List.length_cons]
        refine ⟨?_, trivial, List.perm_cons_append_cons y perm⟩
        rw [← Nat.add_assoc i, Nat.add_right_comm i xs.length 1,
          ← Nat.add_assoc _ ys.length, Nat.add_sub_add_right]
    | false =>
      have stay : survivors gone (x :: xs) = x :: survivors gone xs := by simp [survivors, hx]
      rw [stay, List.length_cons, List.length_cons, Nat.succ_add] at ok
      obtain ⟨positions, values, perm⟩ := ih supply (i+1) (Nat.le_of_succ_le_succ ok)
      dsimp only
      rw [scatter.eq_def]
      simp only [stay, dense, holes, hx, Bool.false_eq_true, ite_false, List.cons_append,
        positions, values, List.length_cons]
      refine ⟨?_, trivial, .cons _ perm⟩
      rw [← Nat.add_assoc i, Nat.add_right_comm i xs.length 1,
        Nat.add_right_comm _ 1 supply.length, Nat.add_sub_add_right]

theorem sparse_exact (old coming : List α) :
    let n := split gone old coming
    let dst := holes gone 0 (front gone old coming) ++ List.range' old.length (n - old.length)
    sparse gone old coming = dst.zip (coming ++ donors gone old coming) ∧
    dst.length = (coming ++ donors gone old coming).length ∧
    (compact gone old coming).Perm (survivors gone old ++ coming) ∧
    (compact gone old coming).length = n := by
  obtain ⟨positions, values, perm⟩ := scatter_exact gone _ _ 0 (enough gone old coming)
  rw [balance, Nat.zero_add] at positions
  have fix : List.range' (front gone old coming).length
      (split gone old coming - (front gone old coming).length) =
      List.range' old.length (split gone old coming - old.length) := by
    rw [front, List.length_take]
    rcases Nat.le_total old.length (split gone old coming) with ge | le
    · rw [Nat.min_eq_right ge]
    · rw [Nat.min_eq_left le, Nat.sub_self, Nat.sub_eq_zero_of_le le]
      rfl
  rw [fix] at positions
  have order : (compact gone old coming).Perm (survivors gone old ++ coming) := by
    apply perm.trans
    rw [replacements, donors]
    have tail := (List.perm_append_comm (l₁ := coming)
      (l₂ := (survivors gone (old.drop (split gone old coming))).reverse)).trans
        ((List.reverse_perm _).append_right _)
    have h := tail.append_left (survivors gone (front gone old coming))
    rw [← List.append_assoc _ (survivors gone _) coming, front, keeps] at h
    exact h
  refine ⟨List.zip_of_prod positions values, ?_, order, ?_⟩
  · have h := (hole_balance gone old coming).2.1
    simp only [List.length_append, List.length_range']
    exact h
  · rw [order.length_eq, List.length_append]; rfl

end Lists
end Relr.Dual.Compact
