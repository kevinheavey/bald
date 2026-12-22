import PeLinkView

/-! Binary search, which is how Windows finds functions, exception handlers
and resources. It works only if the rows are in order. -/
namespace PeLink

/-- Find the row where `probe` is `eq`. It is `lt` if the target comes
before the row and `gt` if it comes after. -/
def search (probe : Nat → Ordering) (low high : Nat) : Option Nat :=
  if low < high then
    let mid := low+(high-low)/2
    match probe mid with
    | .eq => some mid
    | .lt => search probe low mid
    | .gt => search probe (mid+1) high
  else none
termination_by high-low
decreasing_by all_goals omega

/-- Of two rows, the target is after the first or before the second. -/
def Ordered (probe : Nat → Ordering) (n : Nat) : Prop :=
  ∀ i j, i < j → j < n → probe i = .gt ∨ probe j = .lt

theorem search_hit {probe : Nat → Ordering} {low high i : Nat} (h : search probe low high = some i) :
    low ≤ i ∧ i < high ∧ probe i = .eq := by
  fun_induction search probe low high with
  | case1 low high lt mid eq => simp only [Option.some.injEq] at h; subst h; exact ⟨by omega,by omega,eq⟩
  | case2 low high lt mid eq ih => obtain ⟨a,b,c⟩ := ih h; exact ⟨by omega,by omega,c⟩
  | case3 low high lt mid eq ih => obtain ⟨a,b,c⟩ := ih h; exact ⟨by omega,by omega,c⟩
  | case4 => cases h

private theorem search_finds {probe : Nat → Ordering} {n low high i : Nat} (ok : Ordered probe n)
    (hi : high ≤ n) (le : low ≤ i) (lt : i < high) (eq : probe i = .eq) : search probe low high = some i := by
  fun_induction search probe low high with
  | case1 low high _ mid hit =>
    rcases Nat.lt_trichotomy mid i with h | h | h
    · have := ok mid i h (by omega); simp_all
    · rw [h]
    · have := ok i mid h (by omega); simp_all
  | case2 low high _ mid hit ih =>
    refine ih (by omega) le ?_
    rcases Nat.lt_trichotomy mid i with h | h | h
    · have := ok mid i h (by omega); simp_all
    · simp_all
    · exact h
  | case3 low high _ mid hit ih =>
    refine ih hi ?_ lt
    rcases Nat.lt_trichotomy mid i with h | h | h
    · exact h
    · simp_all
    · have := ok i mid h (by omega); simp_all
  | case4 => omega

/-- In ordered rows the search finds the one that matches, if there is
one. No other way of halving the range could give a different answer. -/
theorem search_exact {probe : Nat → Ordering} {n i : Nat} (ok : Ordered probe n) :
    search probe 0 n = some i ↔ i < n ∧ probe i = .eq :=
  ⟨fun h => (search_hit h).2,fun h => search_finds ok (Nat.le_refl n) (Nat.zero_le i) h.1 h.2⟩

/-- Each row is related to the next. -/
def adjacent [Inhabited α] (r : α → α → Bool) (xs : Array α) : Bool :=
  (List.range (xs.size-1)).all fun i => r xs[i]! xs[i+1]!

theorem adjacent_all [Inhabited α] {r : α → α → Bool} {xs : Array α}
    (trans : ∀ a b c, r a b = true → r b c = true → r a c = true) (h : adjacent r xs = true) :
    ∀ i j, i < j → j < xs.size → r xs[i]! xs[j]! = true := by
  simp only [adjacent,List.all_eq_true,List.mem_range] at h
  intro i j lt
  induction lt with
  | refl => intro lt; exact h i (by omega)
  | step _ ih => intro lt; exact trans _ _ _ (ih (by omega)) (h _ (by omega))

/-- Whether a function's row is not empty and comes before another. -/
def Unwind.before (a b : Unwind) : Bool := a.start < a.stop && a.stop ≤ b.start

theorem Unwind.before_trans (a b c : Unwind) (h : a.before b = true) (k : b.before c = true) : a.before c = true := by
  simp only [before,Bool.and_eq_true,decide_eq_true_eq] at *
  omega

private def side (rows : Array Unwind) (pc i : Nat) : Ordering :=
  if pc < rows[i]!.start then .lt else if rows[i]!.stop ≤ pc then .gt else .eq

/-- Find the row of the function that holds an address. -/
def lookup (rows : Array Unwind) (pc : Nat) : Option Unwind :=
  (search (side rows pc) 0 rows.size).map (rows[·]!)

theorem lookup_mem {rows : Array Unwind} {pc : Nat} {r : Unwind} (h : lookup rows pc = some r) : r ∈ rows := by
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
  have := (search_hit hi).2.1
  simp [this]

/-- In an ordered table, the search finds a row exactly if the function
that it describes holds the address. -/
theorem lookup_exact {rows : Array Unwind} (h : adjacent Unwind.before rows = true) {pc : Nat} {r : Unwind} :
    lookup rows pc = some r ↔ r ∈ rows ∧ r.start ≤ pc ∧ pc < r.stop := by
  have order : Ordered (side rows pc) rows.size := by
    intro i j lt hj
    have := adjacent_all Unwind.before_trans h i j lt hj
    simp only [Unwind.before,Bool.and_eq_true,decide_eq_true_eq] at this
    simp only [side]
    by_cases a : pc < rows[j]!.start
    · exact .inr (by simp [a])
    · exact .inl (by rw [ite_eq_right (by omega),ite_eq_left (by omega)])
  have hit (i : Nat) : side rows pc i = .eq ↔ rows[i]!.start ≤ pc ∧ pc < rows[i]!.stop := by
    simp only [side]
    split
    · simp; omega
    · split <;> simp <;> omega
  constructor
  · intro found
    refine ⟨lookup_mem found,?_⟩
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp found
    exact (hit i).mp ((search_exact order).mp hi).2
  · rintro ⟨mem,range⟩
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp mem
    refine Option.map_eq_some_iff.mpr ⟨i,(search_exact order).mpr ⟨hi,(hit i).mpr ?_⟩,by simp [hi]⟩
    simpa [hi] using range

/-- Whether a sorted table lists an address. -/
def listed (xs : Array Nat) (a : Nat) : Bool := (search (fun i => compare a xs[i]!) 0 xs.size).isSome

theorem listed_exact {xs : Array Nat} (h : adjacent (· < ·) xs = true) {a : Nat} : listed xs a = true ↔ a ∈ xs := by
  have order : Ordered (fun i => compare a xs[i]!) xs.size := by
    intro i j lt hj
    have := adjacent_all (by simp only [decide_eq_true_eq]; omega) h i j lt hj
    simp only [decide_eq_true_eq] at this
    simp only [Nat.compare_eq_gt,Nat.compare_eq_lt]
    omega
  simp only [listed,Option.isSome_iff_exists,search_exact order,Nat.compare_eq_eq,Array.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,by simp [hi]⟩
  · rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,by simp [hi]⟩

end PeLink
