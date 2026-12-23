import SystemLinkMachine

/-! The table in `.eh_frame_hdr` and the search that an unwinder does in it. -/
namespace SystemLink.Unwind

/-- The start of a function and the address of its frame description. -/
abbrev Row := Nat × Nat

def sorted (rows : Array Row) : Bool :=
  (List.range (rows.size-1)).all fun i => decide ((rows[i]!).1 ≤ (rows[i+1]!).1)

/-- The last row in `lo..hi` at or below `pc`, by bisection. -/
def search (rows : Array Row) (pc : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if hi ≤ lo+1 then lo else
      let mid := (lo+hi)/2
      if (rows[mid]!).1 ≤ pc then search rows pc fuel mid hi else search rows pc fuel lo mid

/-- The row that the unwinder takes for a code address. -/
def lookup (rows : Array Row) (pc : Nat) : Row := rows[search rows pc rows.size 0 rows.size]!

theorem sorted_le {rows : Array Row} (h : sorted rows = true) {i j : Nat} (le : i ≤ j) (lt : j < rows.size) :
    (rows[i]!).1 ≤ (rows[j]!).1 := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]; exact Nat.le_refl _
    · have step := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq] at step
      exact Nat.le_trans (ih (by omega) (by omega)) step

theorem search_spec {rows : Array Row} (order : sorted rows = true) {pc fuel lo hi : Nat} (enough : hi-lo ≤ fuel)
    (lt : lo < hi) (stop : hi ≤ rows.size) (low : (rows[lo]!).1 ≤ pc)
    (high : ∀ j, hi ≤ j → j < rows.size → pc < (rows[j]!).1) :
    let i := search rows pc fuel lo hi
    i < rows.size ∧ (rows[i]!).1 ≤ pc ∧ ∀ j, i < j → j < rows.size → pc < (rows[j]!).1 := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ fuel ih =>
    unfold search
    split
    · exact ⟨by omega,low,fun j a b => high j (by omega) b⟩
    · simp only
      split
      next le => exact ih (by omega) (by omega) stop le high
      next gt =>
        exact ih (by omega) (by omega) (by omega) low fun j a b => by
          by_cases h : hi ≤ j
          · exact high j h b
          · exact Nat.lt_of_lt_of_le (by omega) (sorted_le order a b)

theorem search_lt {rows : Array Row} (q : Nat) : ∀ fuel lo hi, hi ≤ rows.size → lo < rows.size →
    search rows q fuel lo hi < rows.size := by
  intro fuel
  induction fuel with
  | zero => intro lo hi _ lt; exact lt
  | succ n ih =>
    intro lo hi le lt
    unfold search
    split
    · exact lt
    · simp only
      split
      · exact ih _ _ le (by omega)
      · exact ih _ _ (by omega) lt

/-- If the start of a function finds its row, then so does every address
before the start of the next function. -/
theorem lookup_spec {rows : Array Row} (order : sorted rows = true) (some_ : rows.size ≠ 0) {code pc : Nat}
    (hit : (lookup rows code).1 = code) (le : code ≤ pc)
    (nearest : ∀ row ∈ rows, row.1 ≤ code ∨ pc < row.1) : lookup rows pc = lookup rows code := by
  have low : (rows[0]!).1 ≤ code := by
    have := sorted_le order (Nat.zero_le _) (search_lt code rows.size 0 rows.size (Nat.le_refl _) (by omega))
    unfold lookup at hit
    rwa [hit] at this
  have one := search_spec order (pc := code) (Nat.sub_le _ _) (Nat.pos_of_ne_zero some_) (Nat.le_refl _) low
    (fun j a b => absurd b (by omega))
  have two := search_spec order (pc := pc) (Nat.sub_le _ _) (Nat.pos_of_ne_zero some_) (Nat.le_refl _)
    (Nat.le_trans low le) (fun j a b => absurd b (by omega))
  simp only at one two
  have eq : search rows pc rows.size 0 rows.size = search rows code rows.size 0 rows.size := by
    rcases Nat.lt_trichotomy (search rows pc rows.size 0 rows.size) (search rows code rows.size 0 rows.size) with h | h | h
    · have := two.2.2 _ h one.1
      omega
    · exact h
    · have := one.2.2 _ h two.1
      have mem : rows[search rows pc rows.size 0 rows.size]! ∈ rows := by
        rw [getElem!_pos rows _ two.1]
        exact Array.getElem_mem two.1
      rcases nearest _ mem with g | g <;> omega
  unfold lookup
  rw [eq]

/-- Follow the length words from file position `p` to the first zero. -/
def walk (m : Machine) (b : ByteArray) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, p =>
    if p+4 > b.size then none else
      let n := m.read b p 4
      if n == 0 then some p else walk m b fuel (p+4+n)

end SystemLink.Unwind
