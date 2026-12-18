import RelrPlannerMir

/-! The loaded-range index of bald-elf-replace-{plan,spans}. Addresses are
queried before any replacement. Saturating endpoints are inclusive. -/
namespace Relr.Planner

def Hit (a : Nat) (s : Span) := s.first ≤ a ∧ a ≤ s.last

def Gap (s t : Span) := s.last + 1 < t.first
def Ordered (xs : List Span) := xs.Pairwise fun x y => x.first ≤ y.first

private theorem hit_cons (a : Nat) (x : Span) (xs : List Span) :
    (∃ s ∈ x :: xs, Hit a s) ↔ Hit a x ∨ ∃ s ∈ xs, Hit a s := by
  simp [or_and_right, exists_or]

theorem merge_correct (c : Span) (xs : List Span) (order : Ordered (c :: xs)) :
    (merge c xs).Pairwise Gap ∧
    (∀ s ∈ merge c xs, c.first ≤ s.first) ∧
    (∀ a, (∃ s ∈ merge c xs, Hit a s) ↔ ∃ s ∈ c :: xs, Hit a s) := by
  induction xs generalizing c with
  | nil => simp [merge]
  | cons x xs ih =>
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp order
    obtain ⟨cx, cl⟩ := List.forall_mem_cons.mp le
    rw [merge]
    split
    · rename_i gap
      obtain ⟨pw, lower, eq⟩ := ih x tail
      refine ⟨List.pairwise_cons.mpr ⟨?_, pw⟩, ?_, ?_⟩
      · intro s hs
        have := lower s hs
        unfold Gap
        omega
      · exact List.forall_mem_cons.mpr ⟨Nat.le_refl _, fun s hs => Nat.le_trans cx (lower s hs)⟩
      · intro a
        simp only [hit_cons, eq]
    · rename_i connected
      obtain ⟨pw, lower, eq⟩ := ih ⟨c.first, max c.last x.last⟩
        (List.pairwise_cons.mpr ⟨cl, (List.pairwise_cons.mp tail).2⟩)
      refine ⟨pw, lower, ?_⟩
      intro a
      rw [eq]
      simp only [hit_cons]
      unfold Hit
      rw [← or_assoc]
      apply or_congr_left
      simp only
      omega

private theorem ordered_get {ss : List Span} (pw : ss.Pairwise Gap)
    (valid : ∀ s ∈ ss, s.first ≤ s.last)
    {i j : Nat} (ij : i ≤ j) (hj : j < ss.length) :
    ss[i].first ≤ ss[j].first := by
  obtain rfl | lt := Nat.eq_or_lt_of_le ij
  · exact Nat.le_refl _
  have g := List.pairwise_iff_getElem.mp pw i j (by omega) hj lt
  have v := valid _ (List.getElem_mem ss i (by omega))
  unfold Gap at g
  omega

private theorem search_exact (a fuel : Nat) (ss : List Span) (pw : ss.Pairwise Gap)
    (valid : ∀ s ∈ ss, s.first ≤ s.last)
    (size : ss.length ≤ fuel) (positive : 0 < ss.length)
    (entry : ss[0].first ≤ a) :
    search a fuel ss ↔ ∃ s ∈ ss, Hit a s := by
  induction fuel generalizing ss with
  | zero => omega
  | succ fuel ih =>
    rw [search]
    split
    · rename_i long
      let k := ss.length / 2
      have pos : 0 < k := by omega
      have small : k < ss.length := by omega
      have mid : k ≤ ss.length - k := by omega
      simp only [getElem!_pos ss (ss.length / 2) small]
      split
      · rename_i right
        change ss[k].first ≤ a at right
        have plen : 0 < (ss.drop k).length := by simp; omega
        have start : (ss.drop k)[0].first ≤ a := by simpa [List.getElem_drop] using right
        rw [ih (ss.drop k) (pw.sublist (List.drop_sublist _ _))
            (fun s hs => valid s (List.mem_of_mem_drop hs)) (by simp; omega) plen start]
        constructor
        · rintro ⟨s,hs,hit⟩
          exact ⟨s,List.mem_of_mem_drop hs,hit⟩
        · rintro ⟨s,hs,hit⟩
          obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hs
          have le : k ≤ i := by
            apply Classical.byContradiction; intro bad
            have g := List.pairwise_iff_getElem.mp pw i k hi small (by omega)
            unfold Gap at g
            unfold Hit at hit
            omega
          refine ⟨_, List.mem_iff_getElem.mpr ⟨i-k, by simp; omega, ?_⟩, hit⟩
          simp only [List.getElem_drop, Nat.add_sub_of_le le]
      · rename_i left
        change ¬ss[k].first ≤ a at left
        let n := ss.length - k
        have plen : 0 < (ss.take n).length := by simp [n]; omega
        have start : (ss.take n)[0].first ≤ a := by rw [← List.getElem_take ss positive (show 0 < n by omega)]; exact entry
        rw [ih (ss.take n) (pw.sublist (List.take_sublist _ _))
            (fun s hs => valid s (List.mem_of_mem_take hs)) (by simp [n]; omega) plen start]
        constructor
        · rintro ⟨s,hs,hit⟩
          exact ⟨s,List.mem_of_mem_take hs,hit⟩
        · rintro ⟨s,hs,hit⟩
          obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hs
          have lt : i < k := by
            apply Classical.byContradiction; intro bad
            have g := ordered_get pw valid (i:=k) (by omega) hi
            unfold Hit at hit
            omega
          refine ⟨_, List.mem_iff_getElem.mpr ⟨i, by simp [n]; omega, ?_⟩, hit⟩
          exact (List.getElem_take ss hi (show i < n by omega)).symm
    · cases ss with
      | nil => contradiction
      | cons s tail =>
        have : tail = [] := by apply List.eq_nil_of_length_eq_zero; simp_all
        subst tail
        simp [Option.any, Hit, show s.first ≤ a from entry]

private theorem merge_valid (c : Span) (xs : List Span)
    (valid : ∀ s ∈ c :: xs, s.first ≤ s.last) :
    ∀ s ∈ merge c xs, s.first ≤ s.last := by
  induction xs generalizing c with
  | nil => exact valid
  | cons x xs ih =>
    obtain ⟨hc,rest⟩ := List.forall_mem_cons.mp valid
    rw [merge]
    split
    · exact List.forall_mem_cons.mpr ⟨hc, ih x rest⟩
    · exact ih _ (List.forall_mem_cons.mpr
        ⟨Nat.le_trans hc (Nat.le_max_left _ _), (List.forall_mem_cons.mp rest).2⟩)

private theorem contains_correct (a : Nat) (ss : List Span)
    (pw : ss.Pairwise Gap) (valid : ∀ s ∈ ss, s.first ≤ s.last) :
    contains ss a ↔ ∃ s ∈ ss, Hit a s := by
  cases ss with
  | nil => simp [contains, Option.any]
  | cons s tail =>
    simp only [contains, List.head?_cons, Option.any, Bool.and_eq_true, decide_eq_true_eq]
    by_cases first : s.first ≤ a
    · rw [and_iff_right first]
      exact search_exact a _ _ pw valid (by omega) (by simp) first
    · simp only [first, false_and, false_iff]
      rintro ⟨t,mem,hit⟩
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
      exact first (Nat.le_trans (ordered_get pw valid (Nat.zero_le i) hi) hit.1)

/-- The production retirement boundary is the union of the old loaded
ranges of replaced objects. Empty, overlapping and adjacent sections are
allowed, as are repeated ranges, executable sections and overflow at 2^64. -/
theorem retirement_of_sorted (os : List Old) (a : Nat) (fits : a < 2^64)
    (bound : ∀ o ∈ os, ∀ r ∈ o.ranges, r.start < 2^64)
    (sorted : List Span) (order : Ordered sorted)
    (perm : sorted.Perm (inputSpans os)) :
    contains (compact sorted) a ↔
      ∃ o ∈ os, o.present = false ∧ ∃ r ∈ o.ranges, r.start ≤ a ∧ a < r.start + r.size := by
  have flatten : os.foldr (fun o acc => ranges o ++ acc) [] = os.bind ranges := by
    clear perm bound
    induction os <;> simp_all [List.bind]
  have mem (s : Span) : s ∈ sorted ↔ ∃ o ∈ os, o.present = false ∧
      ∃ r ∈ o.ranges, occupied r = some s := by
    rw [perm.mem_iff, inputSpans, flatten]
    simp only [List.mem_filterMap, List.mem_bind, ranges]
    constructor
    · rintro ⟨r,⟨o,ho,h⟩,e⟩
      cases present : o.present <;> simp [present] at h
      exact ⟨o,ho,present,r,h,e⟩
    · rintro ⟨o,ho,h,r,hr,e⟩
      exact ⟨r,⟨o,ho,by simpa [h] using hr⟩,e⟩
  have valid : ∀ s ∈ sorted, s.first ≤ s.last := by
    intro s hs
    obtain ⟨o,ho,_,r,hr,e⟩ := (mem s).mp hs
    unfold occupied at e
    split at e
    · contradiction
    injection e with he
    subst s
    have := bound o ho r hr
    simp only
    omega
  have eq : contains (compact sorted) a ↔ ∃ s ∈ sorted, Hit a s := by
    cases h : sorted with
    | nil => simp [compact, contains, Option.any]
    | cons c xs =>
      rw [h] at order valid
      obtain ⟨pw,_,hit⟩ := merge_correct c xs order
      exact (contains_correct a _ pw (merge_valid c xs valid)).trans (hit a)
  rw [eq]
  constructor
  · rintro ⟨s,hs,ha⟩
    obtain ⟨o,ho,h,r,hr,e⟩ := (mem s).mp hs
    refine ⟨o,ho,h,r,hr,?_⟩
    unfold occupied at e
    split at e
    · contradiction
    injection e with he
    subst s
    simp only [Hit] at ha
    omega
  · rintro ⟨o,ho,h,r,hr,lo,hi⟩
    have ne : ¬r.size < 1 := by omega
    refine ⟨_, (mem _).mpr ⟨o,ho,h,r,hr,by rw [occupied, if_neg ne]⟩, ?_⟩
    simp only [Hit]
    omega

theorem retirement (os : List Old) (a : Nat) (fits : a < 2^64)
    (bound : ∀ o ∈ os, ∀ r ∈ o.ranges, r.start < 2^64) :
    contains (index os) a ↔
      ∃ o ∈ os, o.present = false ∧ ∃ r ∈ o.ranges, r.start ≤ a ∧ a < r.start + r.size := by
  apply retirement_of_sorted os a fits bound ((inputSpans os).mergeSort (fun x y => decide (x.first ≤ y.first)))
  · have h := List.mergeSort_sorted (le := fun x y : Span => decide (x.first ≤ y.first))
      (by intro x y z; simp; omega) (by intro x y; simp; omega) (inputSpans os)
    simpa [Ordered] using h
  · exact List.mergeSort_perm _ _

end Relr.Planner
