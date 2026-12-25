import ImagePlaces

/-! Ranges that share no byte, as pairs instead of a sorted list. -/
namespace SystemLink.Stages.LayoutImage

theorem apart_pairs {l : List (Nat × Nat)} (h : apart l = true) : l.Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 ∨ s.2 = 0 ∨ t.2 = 0 := by
  have step : ∀ m : List (Nat × Nat), ((m.zip (m.drop 1)).all fun (s,t) => s.1+s.2 ≤ t.1) = true → m.Pairwise fun s t => s.1+s.2 ≤ t.1 := by
    intro m
    induction m with
    | nil => simp
    | cons a m ih =>
      cases m with
      | nil => simp
      | cons b m =>
        intro all
        simp only [List.drop_succ_cons,List.drop_zero,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at all ih
        have rest := ih (by simpa using all.2)
        refine List.pairwise_cons.mpr ⟨fun t mem => ?_,rest⟩
        rcases List.mem_cons.mp mem with rfl|mem
        · exact all.1
        · have := (List.pairwise_cons.mp rest).1 t mem; omega
  have sorted := step _ h
  have back : (l.filter (·.2 != 0)).Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 :=
    (List.Perm.pairwise_iff (fun h => h.symm) (List.mergeSort_perm _ _)).mp (sorted.imp .inl)
  rw [List.pairwise_filter] at back
  refine back.imp fun {s t} h => ?_
  by_cases s0 : s.2 = 0
  · exact .inr (.inr (.inl s0))
  by_cases t0 : t.2 = 0
  · exact .inr (.inr (.inr t0))
  rcases h (by simpa using s0) (by simpa using t0) with h|h
  · exact .inl h
  · exact .inr (.inl h)

theorem pairs_apart {l : List (Nat × Nat)} (h : l.Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 ∨ s.2 = 0 ∨ t.2 = 0) : apart l = true := by
  have step : ∀ m : List (Nat × Nat), m.Pairwise (fun s t => s.1+s.2 ≤ t.1) → ((m.zip (m.drop 1)).all fun (s,t) => s.1+s.2 ≤ t.1) = true := by
    intro m
    induction m with
    | nil => simp
    | cons a m ih =>
      cases m with
      | nil => simp
      | cons b m =>
        intro all
        have := List.pairwise_cons.mp all
        simp only [List.drop_succ_cons,List.drop_zero,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ih ⊢
        exact ⟨this.1 b (by simp),by simpa using ih this.2⟩
  refine step _ ?_
  have kept : ((l.filter (·.2 != 0)).mergeSort fun s t => s.1 ≤ t.1).Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 ∨ s.2 = 0 ∨ t.2 = 0 :=
    (List.Perm.pairwise_iff (fun h => by rcases h with h|h|h|h <;> simp [h]) (List.mergeSort_perm _ _)).mpr (h.sublist List.filter_sublist)
  have sorted := List.pairwise_mergeSort (le := fun s t : Nat × Nat => decide (s.1 ≤ t.1)) (fun a b c h k => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) (l.filter (·.2 != 0))
  refine (kept.and sorted).imp_of_mem fun {s t} ms mt h => ?_
  have some_ {s} (m : s ∈ (l.filter (·.2 != 0)).mergeSort fun s t => s.1 ≤ t.1) : s.2 ≠ 0 := by
    have := (List.mem_filter.mp ((List.mergeSort_perm _ _).subset m)).2
    simpa using this
  have a := some_ ms; have b := some_ mt
  have le := of_decide_eq_true h.2
  omega

end SystemLink.Stages.LayoutImage
