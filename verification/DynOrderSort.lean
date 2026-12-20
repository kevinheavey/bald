import DynOrderScatter

namespace Relr.Dynamic.Order
variable {α : Type} (cat : α → Nat) (xs : List α)

theorem range_sorted (cmp : α → α → Bool)
    (process : List α → List α)
    (perm : ∀ ys, (process ys).Perm ys)
    (localSort : ∀ c, (process (bucket cat xs c)).Pairwise (fun a b => cmp a b))
    (cross : ∀ a ∈ xs, ∀ b ∈ xs, cat a < cat b → cmp a b) (n : Nat) :
    (ranges cat xs process n).Pairwise (fun a b => cmp a b) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [ranges,List.pairwise_append]
    refine ⟨ih,localSort n,?_⟩
    intro a ha b hb
    obtain ⟨ma,h⟩ := List.mem_filter.mp ((range_perm cat xs process perm n).mem_iff.mp ha)
    obtain ⟨mb,e⟩ := List.mem_filter.mp ((perm _).mem_iff.mp hb)
    exact cross a ma b mb (by rw [eq_of_beq e]; exact of_decide_eq_true h)

/-- Filtering by an arbitrary tie key preserves the entire sublist, even
if two records are indistinguishable except for their addends. -/
theorem range_stable (p : α → Bool) (process : List α → List α)
    (same : ∀ a ∈ xs, p a → ∀ b ∈ xs, p b → cat a = cat b)
    (stable : ∀ c, (process (bucket cat xs c)).filter p = (bucket cat xs c).filter p)
    (n : Nat) :
    (ranges cat xs process n).filter p = (lower cat xs n).filter p := by
  induction n with
  | zero => simp [ranges,lower]
  | succ n ih =>
    rw [ranges,List.filter_append,ih,stable]
    by_cases hit : ∃ x ∈ xs, p x ∧ cat x = n
    · obtain ⟨x,hx,px,eq⟩ := hit
      have miss : (lower cat xs n).filter p = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha pa
        obtain ⟨ma,h⟩ := List.mem_filter.mp ha
        have lt : cat a < n := of_decide_eq_true h
        have := same a ma pa x hx px
        omega
      rw [miss,List.nil_append]
      unfold bucket lower
      rw [List.filter_filter,List.filter_filter]
      apply List.filter_congr
      intro a ha
      by_cases pa : p a
      · simp [pa,same a ha pa x hx px,eq]
      · simp [pa]
    · have miss : (bucket cat xs n).filter p = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha pa
        obtain ⟨ma,e⟩ := List.mem_filter.mp ha
        exact hit ⟨a,ma,pa,eq_of_beq e⟩
      rw [miss,List.append_nil]
      unfold lower
      rw [List.filter_filter,List.filter_filter]
      apply List.filter_congr
      intro a ha
      by_cases pa : p a
      · have ne : cat a ≠ n := fun eq => hit ⟨a,ha,pa,eq⟩
        simp [pa,show cat a < n+1 ↔ cat a < n by omega]
      · simp [pa]

private theorem connected {cmp : α → α → Bool} (total : ∀ a b, (!cmp a b) → cmp b a)
    (a b : α) : cmp a b || cmp b a := by
  cases h : cmp a b with
  | true => rfl
  | false => exact total a b (by simp [h])

theorem stable_sort (p : α → Bool) (cmp : α → α → Bool)
    (trans : ∀ a b c, cmp a b → cmp b c → cmp a c)
    (total : ∀ a b, (!cmp a b) → cmp b a)
    (tie : ∀ a, p a → ∀ b, p b → cmp a b) :
    (xs.mergeSort cmp).filter p = xs.filter p := by
  have h : (xs.filter p).Pairwise (fun a b => cmp a b) := by
    have q : (xs.filter p).Pairwise (fun _ _ => True) :=
      List.pairwise_of_forall (fun _ _ => trivial)
    exact q.imp_of_mem fun ha hb _ => tie _ (List.mem_filter.mp ha).2 _ (List.mem_filter.mp hb).2
  have sub := (List.sublist_mergeSort (xs := xs) trans (connected total) h List.filter_sublist).filter p
  rw [List.filter_eq_self.mpr (fun a ha => (List.mem_filter.mp ha).2)] at sub
  exact (sub.eq_of_length ((List.mergeSort_perm xs cmp).filter p).length_eq.symm).symm

abbrev Key := Nat × Nat × Nat
def leKey (a b : Key) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧
    (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2))))

def compareBy (key : α → Key) (x y : α) := leKey (key x) (key y)

theorem transitive (key : α → Key) (a b c : α)
    (ab : compareBy key a b) (bc : compareBy key b c) : compareBy key a c := by
  simp [compareBy,leKey] at *
  omega

theorem total (key : α → Key) (a b : α)
    (ab : (!compareBy key a b)) : compareBy key b a := by
  simp [compareBy,leKey] at *
  omega

def finish (key : α → Key) (ys : List α) := ys.mergeSort (compareBy key)

/-- The per-run key omits the common category. -/
def localKey (key : α → Key) (x : α) : Key := (0,(key x).2)

def arranged (key : α → Key) (ys : List α) :=
  ranges (fun x => (key x).1) ys (finish (localKey key)) 4

theorem sorted (key : α → Key) :
    (arranged key xs).Pairwise (fun a b => compareBy key a b) := by
  apply range_sorted _ _ _ _ (fun _ => List.mergeSort_perm _ _)
  · intro c
    have h := List.pairwise_mergeSort (transitive (localKey key)) (connected (total (localKey key)))
      (bucket (fun x => (key x).1) xs c)
    apply h.imp_of_mem
    intro a b ha hb rel
    have ea : (key a).1 = c := eq_of_beq (List.mem_filter.mp (List.mem_mergeSort.mp ha)).2
    have eb : (key b).1 = c := eq_of_beq (List.mem_filter.mp (List.mem_mergeSort.mp hb)).2
    simpa [compareBy,leKey,localKey,ea,eb] using rel
  · intro a _ b _ lt
    simp [compareBy,leKey,lt]

theorem stable (key : α → Key) (bound : ∀ x ∈ xs, (key x).1 < 4) (k : Key) :
    (arranged key xs).filter (fun x => key x == k) = xs.filter (fun x => key x == k) := by
  unfold arranged
  rw [range_stable]
  · have eq : lower (fun x => (key x).1) xs 4 = xs :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (bound x hx)
    rw [eq]
  · intro a _ ha b _ hb
    rw [eq_of_beq ha,eq_of_beq hb]
  · intro c
    exact stable_sort _ _ _ (transitive _) (total _) (by
      intro x hx y hy
      simp [compareBy,leKey,localKey,eq_of_beq hx,eq_of_beq hy])

/-- The single-symbol path buckets by the number of sampled pivots no
greater than the position. Repeated pivots may create empty intervals. -/
def bin (pivots : List Nat) (pos : Nat) := (pivots.filter (fun p => decide (p ≤ pos))).length

theorem monotone (pivots : List Nat) {a b : Nat} (le : a ≤ b) : bin pivots a ≤ bin pivots b := by
  induction pivots with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    unfold bin at *
    by_cases h : p ≤ a
    · simp [h,Nat.le_trans h le,ih]
    · by_cases e : p ≤ b <;> simp [h,e,ih] <;> omega

theorem bucket_sort (pivots : List Nat) (pos : α → Nat) :
    let key := fun x => ((0,0,pos x) : Key)
    let out := ranges (fun x => bin pivots (pos x)) xs (finish key) (pivots.length+1)
    out.Perm xs ∧ out.Pairwise (fun a b => pos a ≤ pos b) ∧
      ∀ p, out.filter (fun x => pos x == p) = xs.filter (fun x => pos x == p) := by
  let key := fun x => ((0,0,pos x) : Key)
  let cls := fun x => bin pivots (pos x)
  have bound : ∀ x ∈ xs, cls x < pivots.length+1 :=
    fun _ _ => Nat.lt_succ_of_le (List.length_filter_le ..)
  refine ⟨permutation cls xs _ (fun _ => List.mergeSort_perm _ _) bound,?_,?_⟩
  · have h := range_sorted cls xs (compareBy key) (finish key) (fun _ => List.mergeSort_perm _ _)
      (fun _ => List.pairwise_mergeSort (transitive key) (connected (total key)) _) (by
        intro a _ b _ lt
        simp [compareBy,key,leKey]
        exact Nat.le_of_not_ge (fun e => Nat.not_le_of_lt lt (monotone pivots e))) (pivots.length+1)
    simpa [compareBy,key,leKey,cls] using h
  · intro p
    rw [range_stable]
    · have eq : lower cls xs (pivots.length+1) = xs :=
        List.filter_eq_self.mpr fun x hx => decide_eq_true (bound x hx)
      rw [eq]
    · intro a _ ha b _ hb
      rw [eq_of_beq ha,eq_of_beq hb]
    · intro c
      exact stable_sort _ _ _ (transitive _) (total _) (by
        intro a ha b hb
        simp [compareBy,leKey,eq_of_beq ha,eq_of_beq hb])


/-- Two stable sorted permutations are equal. This also justifies
the no-write exit after the ascending-order test. -/
theorem canonical (key : α → Key) {ys : List α}
    (perm : xs.Perm ys)
    (left : xs.Pairwise (fun a b => compareBy key a b))
    (right : ys.Pairwise (fun a b => compareBy key a b))
    (ties : ∀ k, xs.filter (fun a => key a == k) = ys.filter (fun a => key a == k)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => exact perm.symm.eq_nil.symm
  | cons x xs ih =>
    cases ys with
    | nil => exact perm.eq_nil
    | cons y ys =>
      obtain ⟨headL,tailL⟩ := List.pairwise_cons.mp left
      obtain ⟨headR,tailR⟩ := List.pairwise_cons.mp right
      have xy : compareBy key x y := by
        rcases List.mem_cons.mp (perm.mem_iff.mpr (List.mem_cons_self)) with eq|mem
        · simp [eq,compareBy,leKey]
        · exact headL _ mem
      have yx : compareBy key y x := by
        rcases List.mem_cons.mp (perm.mem_iff.mp (List.mem_cons_self)) with eq|mem
        · simp [eq,compareBy,leKey]
        · exact headR _ mem
      have same : key x = key y := by
        simp [compareBy,leKey] at xy yx
        apply Prod.ext
        · omega
        · apply Prod.ext <;> omega
      have e := ties (key x)
      simp [same] at e
      obtain ⟨rfl,_⟩ := e
      apply congrArg (List.cons x)
      apply ih perm.cons_inv tailL tailR
      intro k
      by_cases hit : key x = k <;> simpa [hit] using ties k

theorem early_exit (key : α → Key) (bound : ∀ x ∈ xs, (key x).1 < 4)
    (asc : xs.Pairwise (fun a b => compareBy key a b)) :
    arranged key xs = xs :=
  canonical _ key (permutation _ _ _ (fun _ => List.mergeSort_perm _ _) bound)
    (sorted _ _) asc (stable _ _ bound)

/-- A uniform symbol run may use parallel position ranges instead of
a direct stable comparison sort. The two results agree byte for byte. -/
theorem offset_only (pivots : List Nat) (pos : α → Nat) :
    let key := fun x => ((0,0,pos x) : Key)
    ranges (fun x => bin pivots (pos x)) xs (finish key) (pivots.length+1) = finish key xs := by
  let key := fun x => ((0,0,pos x) : Key)
  obtain ⟨perm,asc,keep⟩ := bucket_sort xs pivots pos
  apply canonical _ key (perm.trans (List.mergeSort_perm _ _).symm) _
    (List.pairwise_mergeSort (transitive _) (connected (total _)) _)
  · rintro ⟨c,s,p⟩
    have rhs := stable_sort xs (fun x => pos x == p) _ (transitive key) (total key) (by
      intro a ha b hb
      simp [compareBy,leKey,key,eq_of_beq ha,eq_of_beq hb])
    by_cases hc : c = 0
    · by_cases hs : s = 0
      · simpa [key,finish,hc,hs] using! (keep p).trans rhs.symm
      · refine Eq.trans (List.filter_eq_nil_iff.mpr ?_) (List.filter_eq_nil_iff.mpr ?_).symm <;> simp [key,Ne.symm hs]
    · refine Eq.trans (List.filter_eq_nil_iff.mpr ?_) (List.filter_eq_nil_iff.mpr ?_).symm <;> simp [key,Ne.symm hc]
  · simpa [compareBy,key,leKey] using asc

theorem no_secondary (key : α → Key) (flat : ∀ x, (key x).2 = (0,0)) :
    arranged key xs = partition (fun x => (key x).1) xs 4 := by
  have eq : finish (localKey key) = id := by
    funext ys
    exact List.mergeSort_of_pairwise (List.pairwise_of_forall fun a b => by
      simp [compareBy,leKey,localKey,flat])
  rw [arranged,eq]; rfl

end Relr.Dynamic.Order
