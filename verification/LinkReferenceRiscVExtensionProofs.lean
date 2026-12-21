import LinkReferenceRiscVExtensions

/-! Every output requirement comes from a selected file. Its version
dominates every occurrence of that extension across the input list. -/
namespace LinkReference.RiscV.Extensions

theorem version_order {a b : Extension} (x : a.minor < 2^64) (y : b.minor < 2^64) :
    key a ≤ key b ↔ a.major < b.major ∨ (a.major = b.major ∧ a.minor ≤ b.minor) := by
  unfold key
  omega

private theorem absent {name : String} {xs : List Extension} (h : name ∉ xs.map Extension.name) :
    latest name xs = ⟨name,0,0⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp only [latest,List.foldr_cons]
    rw [ite_eq_right (by simp [Ne.symm h.1])]
    exact ih h.2

private theorem best (name : String) (xs : List Extension) :
    (latest name xs).name = name ∧
    (∀ e ∈ xs, e.name = name → key e ≤ key (latest name xs)) ∧
    (name ∈ xs.map Extension.name → latest name xs ∈ xs) := by
  induction xs with
  | nil => simp [latest]
  | cons e es ih =>
    have step : latest name (e::es) = if e.name == name && key (latest name es) ≤ key e
        then e else latest name es := rfl
    rw [step]
    split
    · rename_i yes
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
      refine ⟨yes.1,?_,fun _ => List.mem_cons_self⟩
      intro f mem eq
      rcases List.mem_cons.mp mem with rfl | inside
      · exact Nat.le_refl _
      exact Nat.le_trans (ih.2.1 f inside eq) yes.2
    · rename_i no
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at no
      refine ⟨ih.1,?_,?_⟩
      · intro f mem eq
        rcases List.mem_cons.mp mem with rfl | inside
        · exact Nat.le_of_lt (Nat.lt_of_not_ge (fun le => no ⟨eq,le⟩))
        exact ih.2.1 f inside eq
      intro present
      apply List.mem_cons_of_mem
      apply ih.2.2
      by_cases missing : name ∈ es.map Extension.name
      · exact missing
      have first : e.name = name := ((List.mem_cons.mp present).resolve_right missing).symm
      exact False.elim (no ⟨first,by simp [absent missing,key]⟩)

theorem origin {xs e} (mem : e ∈ merge xs) :
    e ∈ xs ∧ ∀ f ∈ xs, f.name = e.name → key f ≤ key e := by
  obtain ⟨name,present,rfl⟩ := List.mem_map.mp mem
  obtain ⟨eq,bound,source⟩ := best name xs
  exact ⟨source (List.mem_eraseDups.mp (List.mem_mergeSort.mp present)),
    fun f h same => bound f h (same.trans eq)⟩

theorem includes {xs e} (mem : e ∈ xs) :
    ∃ out ∈ merge xs, out.name = e.name ∧ key e ≤ key out := by
  have h := best e.name xs
  refine ⟨latest e.name xs,List.mem_map_of_mem ?_,h.1,h.2.1 e mem rfl⟩
  exact List.mem_mergeSort.mpr (List.mem_eraseDups.mpr (List.mem_map_of_mem mem))

end LinkReference.RiscV.Extensions
