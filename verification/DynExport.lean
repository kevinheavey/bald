import DynIndex

/-! Stable GNU hash bucket ordering. A run is an input slice assigned to a
worker. Its destination depends only on the histogram and its local offset,
independently of the order in which workers execute. -/
namespace Relr.Dynamic.Export

variable {α : Type}

/-- Gather the rows with a given key in original order. -/
def matching (key : α → Nat) (xs : List α) (k : Nat) := xs.filter (fun x => key x == k)

def count (key : α → Nat) (n : Nat) (xs : List α) :=
  (List.range n).flatMap (matching key xs)

theorem sorted (key : α → Nat) (n : Nat) (xs : List α) :
    (count key n xs).Pairwise (fun a b => key a ≤ key b) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    have h : ∀ x ∈ matching key xs i, key x = i :=
      fun x hx => eq_of_beq (List.mem_filter.mp hx).2
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb _
    rw [h _ (List.getElem_mem ha),h _ (List.getElem_mem hb)]
    exact Nat.le_refl _
  · apply List.pairwise_lt_range.imp
    intro a b lt x hx y hy
    have ex : key x = a := eq_of_beq (List.mem_filter.mp hx).2
    have ey : key y = b := eq_of_beq (List.mem_filter.mp hy).2
    omega

private theorem extend (key : α → Nat) (n : Nat) (xs : List α) :
    count key (n+1) xs = count key n xs ++ matching key xs n := by
  simp [count,List.range_succ,List.flatMap_append]

private theorem truncateRows (key : α → Nat) (n : Nat) (xs : List α) :
    count key n (xs.filter (fun x => decide (key x < n))) = count key n xs := by
  unfold count List.flatMap
  congr 1
  apply List.map_congr_left
  intro i hi
  have lo := List.mem_range.mp hi
  rw [matching,List.filter_filter,matching]
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp; omega

theorem permutation (key : α → Nat) {n : Nat} {xs : List α}
    (fit : ∀ x ∈ xs, key x < n) : (count key n xs).Perm xs := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact .refl _
    | cons x xs => have h := fit x (by simp); omega
  | succ n ih =>
    let p := fun x => decide (key x < n)
    have tail : matching key xs n = xs.filter (fun x => !p x) := by
      apply List.filter_congr
      intro x hx
      have h := fit x hx
      apply Bool.eq_iff_iff.mpr
      simp [p]; omega
    have good : ∀ x ∈ xs.filter p, key x < n := by
      intro x hx; exact of_decide_eq_true (List.mem_filter.mp hx).2
    rw [extend,← truncateRows,tail]
    exact ((ih good).append (.refl _)).trans (List.filter_append_perm p xs)

theorem stable (key : α → Nat) (n : Nat) (xs : List α) (k : Nat) :
    matching key (count key n xs) k = if k < n then matching key xs k else [] := by
  induction n with
  | zero => simp [count,matching]
  | succ n ih =>
    rw [extend,matching,List.filter_append]
    change matching key (count key n xs) k ++ matching key (matching key xs n) k = _
    rw [ih]
    by_cases eq : k = n
    · subst k; simp [matching,List.filter_filter]
    · have miss : matching key (matching key xs n) k = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x h
        have nk : key x = n := eq_of_beq (List.mem_filter.mp h).2
        simp [nk,Ne.symm eq]
      rw [miss,List.append_nil]; split <;> split <;> first | rfl | omega

/-- Exact group and run prefix. All previous groups precede this run's
previous occurrences of the key. -/
def cursor (key : α → Nat) (all prior : List α) (k : Nat) :=
  (count key k all).length + (matching key prior k).length

theorem scatter (key : α → Nat) (n : Nat) (pre rest : List α) (x : α)
    (fit : key x < n) :
    let xs := pre ++ x::rest
    (count key n xs)[cursor key xs pre (key x)]? = some x := by
  intro xs
  have h : ∃ more, count key n xs =
      count key (key x) xs ++ (matching key pre (key x) ++ x::more) := by
    rw [show n = key x + 1 + (n-(key x+1)) by omega]
    unfold count
    rw [List.range_add,List.flatMap_append,List.range_succ,List.flatMap_append]
    simp [xs,matching,List.filter_append,List.append_assoc]
  obtain ⟨ys,eq⟩ := h
  rw [cursor,eq, List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  simp

def coarse (key : α → Nat) (width : Nat) (runs : List (List α)) (g : Nat) :=
  (runs.map (fun part => matching (fun x => key x / width) part g)).flatten

theorem coalesced (key : α → Nat) (width : Nat) (runs : List (List α)) (g : Nat) :
    coarse key width runs g = matching (fun x => key x / width) runs.flatten g := by
  simp only [coarse,matching,List.filter_flatten]

theorem parallel (key : α → Nat) (n : Nat) (prior later : List (List α))
    (pre rest : List α) (x : α) (fit : key x < n) :
    let runs := prior ++ (pre ++ x::rest)::later
    let index := cursor key runs.flatten prior.flatten (key x) + (matching key pre (key x)).length
    (count key n runs.flatten)[index]? = some x := by
  have h := scatter key n (prior.flatten ++ pre) (rest ++ later.flatten) x fit
  simpa [List.flatten_append,cursor,matching,List.filter_append,List.append_assoc,Nat.add_assoc] using h

/-- Stable low-bit scatter inside each coarse group. -/
def stages (key : α → Nat) (groups width : Nat) (runs : List (List α)) :=
  (List.range groups).flatMap fun g => count (fun x => key x % width) width (coarse key width runs g)

private theorem digits {a b n g : Nat} (p : 0 < n) (small : b < n) :
    (a % n = b ∧ a / n = g) ↔ a = g*n+b := by
  constructor
  · rintro ⟨mod,div⟩
    rw [← mod,← div,Nat.mul_comm]
    exact (Nat.div_add_mod a n).symm
  · rintro rfl
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt small,Nat.add_comm,
      Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt small,Nat.zero_add]
    exact ⟨rfl,rfl⟩

theorem refinement (key : α → Nat) (groups width : Nat) (runs : List (List α))
    (positive : 0 < width) :
    stages key groups width runs = count key (groups*width) runs.flatten := by
  induction groups with
  | zero => simp [stages,count]
  | succ g ih =>
    rw [stages,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    unfold stages at ih
    rw [ih,Nat.succ_mul]; unfold count; rw [List.range_add,List.flatMap_append]
    congr 1
    rw [List.flatMap_map,coalesced]
    unfold List.flatMap
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [matching,matching,List.filter_filter,matching]
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [digits positive (List.mem_range.mp hi)]


private theorem split_sorted (key : α → Nat) (n : Nat) {xs : List α}
    (fit : ∀ x ∈ xs, key x < n+1) (ordered : xs.Pairwise (fun a b => key a ≤ key b)) :
    xs.filter (fun x => decide (key x < n)) ++ matching key xs n = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨first,other⟩ := List.forall_mem_cons.mp fit
    obtain ⟨low,tail⟩ := List.pairwise_cons.mp ordered
    by_cases lt : key a < n
    · have ne : key a ≠ n := by omega
      specialize ih other tail
      simp [matching,lt,ne] at ih ⊢
      exact ih
    · have none : (xs.filter (fun x => decide (key x < n))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have h := low x hx
        simp; omega
      have eq : matching key xs n = xs := by
        apply List.filter_eq_self.mpr
        intro x hx
        have h := low x hx
        have f := other x hx
        simp; omega
      rw [matching] at eq ⊢
      simp [show key a = n by omega,none,eq]

theorem fastPath (key : α → Nat) {n : Nat} {xs : List α} (fit : ∀ x ∈ xs, key x < n)
    (ordered : xs.Pairwise (fun a b => key a ≤ key b)) : count key n xs = xs := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs => have hx := fit x (by simp); omega
  | succ n ih =>
    rw [extend,← truncateRows,ih _ (ordered.filter _),split_sorted key n fit ordered]
    intro x h
    exact of_decide_eq_true (List.mem_filter.mp h).2

/-- Every output bucket gets a unique interval. Width is 2^shift, so
this also covers the one-pass width-one case. -/
theorem chunked (key : α → Nat) (n w : Nat) (runs : List (List α))
    (p : 0 < w) (fit : ∀ x ∈ runs.flatten, key x < n) :
    let groups := (n-1)/w + 1
    stages key groups w runs = count key n runs.flatten := by
  intro groups
  rw [refinement _ _ _ _ p]
  have hi : n ≤ groups*w := by
    have h := Nat.mod_lt (n-1) p
    have e := Nat.div_add_mod (n-1) w
    dsimp only [groups]
    rw [Nat.succ_mul,Nat.mul_comm ((n-1)/w)]
    omega
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le hi
  rw [eq]; clear eq
  induction d with
  | zero => rfl
  | succ d ih =>
    let k := n+d
    have hk : n ≤ k := Nat.le_add_right _ _
    have empty : matching key runs.flatten k = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have q := fit x hx
      simp; omega
    rw [← Nat.add_assoc,extend,ih,empty,List.append_nil]

end Relr.Dynamic.Export
