import ParLaws

/-! A stable sort by a number, of lists whose items have the same number throughout. -/
namespace SortBlocks
variable {α ι : Type} (k : α → Nat)

/-- Two sorted lists are the same if they have the same items in the same order for each number. -/
theorem same_sorted : ∀ l m : List α, l.Pairwise (fun a b => k a ≤ k b) → m.Pairwise (fun a b => k a ≤ k b) →
    (∀ n, l.filter (fun a => decide (k a = n)) = m.filter fun a => decide (k a = n)) → l = m
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, same => by have := same (k y); simp at this
  | x :: xs, [], _, _, same => by have := same (k x); simp at this
  | x :: xs, y :: ys, sl, sm, same => by
    have hx : x ∈ y :: ys := by
      have : x ∈ (x :: xs).filter fun a => decide (k a = k x) := by simp
      rw [same] at this; exact (List.mem_filter.mp this).1
    have hy : y ∈ x :: xs := by
      have : y ∈ (y :: ys).filter fun a => decide (k a = k y) := by simp
      rw [← same] at this; exact (List.mem_filter.mp this).1
    have low : k y ≤ k x := by
      rcases List.mem_cons.mp hx with rfl | h
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.mp sm).1 _ h
    have high : k x ≤ k y := by
      rcases List.mem_cons.mp hy with rfl | h
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.mp sl).1 _ h
    have e : k x = k y := by omega
    have at_ := same (k x)
    rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simp [e])] at at_
    obtain ⟨rfl, tail⟩ := List.cons.inj at_
    rw [same_sorted xs ys (List.pairwise_cons.mp sl).2 (List.pairwise_cons.mp sm).2 fun n => ?_]
    by_cases h : k x = n
    · subst h; exact tail
    · have := same n
      rwa [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_neg (by simpa using h)] at this

/-- The order of the sorts in `ParModel`. -/
abbrev upto (a b : α) : Bool := !decide (k b < k a)

theorem sorted (l : List α) : (l.mergeSort (upto k)).Pairwise fun a b => k a ≤ k b := by
  have := List.pairwise_mergeSort (le := upto k) (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega) (fun a b => by simp; omega) l
  exact this.imp fun h => by simpa using h

theorem stable (l : List α) (n : Nat) : (l.mergeSort (upto k)).filter (fun a => decide (k a = n)) = l.filter fun a => decide (k a = n) := by
  have sub := List.sublist_mergeSort (le := upto k) (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega) (fun a b => by simp; omega)
    (ys := l.filter fun a => decide (k a = n)) (by
      refine List.pairwise_iff_forall_sublist.mpr fun {a b} s => ?_
      have ha := (List.mem_filter.mp (s.subset (show a ∈ [a, b] by simp))).2
      have hb := (List.mem_filter.mp (s.subset (show b ∈ [a, b] by simp))).2
      simp at ha hb ⊢; omega) List.filter_sublist
  have twice := sub.filter (fun a => decide (k a = n))
  rw [List.filter_filter] at twice
  simp only [Bool.and_self] at twice
  exact (twice.eq_of_length ((List.mergeSort_perm l _).filter _).length_eq.symm).symm

/-- A stable sort by a number is the only sorted list with the same items in the same order for each number. -/
theorem sort_unique {l m : List α} (s : m.Pairwise fun a b => k a ≤ k b) (same : ∀ n, m.filter (fun a => decide (k a = n)) = l.filter fun a => decide (k a = n)) :
    l.mergeSort (upto k) = m :=
  same_sorted k _ _ (sorted k l) s fun n => (stable k l n).trans (same n).symm

variable {k} {of : ι → List α} {at_ : ι → Nat}

theorem filter_blocks (one : ∀ i, ∀ a ∈ of i, k a = at_ i) (n : Nat) : ∀ is : List ι,
    (is.flatMap of).filter (fun a => decide (k a = n)) = (is.filter fun i => decide (at_ i = n)).flatMap of
  | [] => rfl
  | i :: is => by
    rw [List.flatMap_cons, List.filter_append, filter_blocks one n is]
    by_cases h : at_ i = n
    · rw [List.filter_cons_of_pos (by simpa using h), List.flatMap_cons, List.filter_eq_self.mpr fun a ha => by simpa using (one i a ha).trans h]
    · rw [List.filter_cons_of_neg (by simpa using h), List.filter_eq_nil_iff.mpr fun a ha => by simpa using fun e => h ((one i a ha).symm.trans e)]; rfl

theorem sorted_blocks (one : ∀ i, ∀ a ∈ of i, k a = at_ i) : ∀ {is : List ι}, is.Pairwise (fun i j => at_ i ≤ at_ j) → (is.flatMap of).Pairwise fun a b => k a ≤ k b
  | [], _ => .nil
  | i :: is, h => by
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp h
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_iff_forall_sublist.mpr fun {a b} s => ?_, sorted_blocks one rest, fun a ha b hb => ?_⟩
    · have := s.subset
      rw [one i a (this (by simp)), one i b (this (by simp))]
    · obtain ⟨j, hj, hb⟩ := List.mem_flatMap.mp hb
      rw [one i a ha, one j b hb]; exact first j hj

/-- **Sorting the items of blocks sorts the blocks**, if a block has one number. -/
theorem sort_items (one : ∀ i, ∀ a ∈ of i, k a = at_ i) (is : List ι) : (is.flatMap of).mergeSort (upto k) = (is.mergeSort (upto at_)).flatMap of :=
  sort_unique k (sorted_blocks one (sorted at_ is)) fun n => by rw [filter_blocks one, filter_blocks one, stable]

/-- Blocks without items can go before the blocks are sorted. -/
theorem sort_some (is : List ι) : ((is.filter fun i => !(of i).isEmpty).mergeSort (upto at_)).flatMap of = (is.mergeSort (upto at_)).flatMap of := by
  have : (is.filter fun i => !(of i).isEmpty).mergeSort (upto at_) = (is.mergeSort (upto at_)).filter fun i => !(of i).isEmpty :=
    sort_unique at_ ((sorted at_ is).filter _) fun n => by
      rw [List.filter_comm, stable, List.filter_comm]
  rw [this]
  induction is.mergeSort (upto at_) with
  | nil => rfl
  | cons i is ih =>
    cases h : (of i).isEmpty with
    | true => rw [List.filter_cons_of_neg (by simp [h]), ih, List.flatMap_cons, List.isEmpty_iff.mp h]; rfl
    | false => rw [List.filter_cons_of_pos (by simp [h]), List.flatMap_cons, List.flatMap_cons, ih]
/-- Blocks sort like their numbers. -/
theorem sort_map {β : Type} {h : β → Nat} {f : ι → β} {is : List ι} (same : ∀ i ∈ is, h (f i) = at_ i) : (is.map f).mergeSort (upto h) = (is.mergeSort (upto at_)).map f := by
  have mem {i} (hi : i ∈ is.mergeSort (upto at_)) : i ∈ is := (List.mergeSort_perm _ _).mem_iff.mp hi
  refine sort_unique h ?_ fun n => ?_
  · rw [List.pairwise_map]
    exact (sorted at_ is).imp_of_mem fun ha hb le => by rw [same _ (mem ha), same _ (mem hb)]; exact le
  · rw [List.filter_map, List.filter_map]
    have eq : ∀ js : List ι, (∀ j ∈ js, j ∈ is) → js.filter ((fun a => decide (h a = n)) ∘ f) = js.filter fun i => decide (at_ i = n) := fun js sub =>
      List.filter_congr fun j hj => by simp only [Function.comp, same j (sub j hj)]
    rw [eq _ fun j hj => mem hj, eq _ fun j hj => hj, stable]
#print axioms sort_items
#print axioms sort_map
#print axioms sort_some
end SortBlocks
