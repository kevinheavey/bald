import SystemLinkUnwind

/-! Searches in tables that are in order of address, so that a comparison takes
about as long as reading the file. Each has a theorem saying that it finds the
same as a look at every row. -/
namespace SystemLink.Compare

/-- The first of `lo..hi` where `p` holds, if it holds from there on. -/
def bisect (p : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if hi ≤ lo then lo else
      let mid := (lo+hi)/2
      if p mid then bisect p fuel lo mid else bisect p fuel (mid+1) hi

theorem bisect_spec {p : Nat → Bool} {n : Nat} (mono : ∀ i j, i ≤ j → j < n → p i = true → p j = true)
    {fuel lo hi : Nat} (enough : hi-lo ≤ fuel) (le : lo ≤ hi) (stop : hi ≤ n)
    (low : ∀ i, i < lo → p i = false) (high : ∀ i, hi ≤ i → i < n → p i = true) :
    let k := bisect p fuel lo hi
    (∀ i, i < k → p i = false) ∧ ∀ i, k ≤ i → i < n → p i = true := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨low,fun i a b => high i (by simp only [bisect] at a; omega) b⟩
  | succ fuel ih =>
    unfold bisect
    split
    · exact ⟨low,fun i a b => high i (by omega) b⟩
    · simp only
      split
      next yes => exact ih (by omega) (by omega) (by omega) low fun i a b => mono _ i a b yes
      next no =>
        refine ih (by omega) (by omega) stop (fun i a => ?_) high
        rw [Bool.eq_false_iff]
        exact fun yes => no (mono i _ (by omega) (by omega) yes)

/-! ## What the loader writes -/

/-- An address and a size. -/
abbrev Span := Nat × Nat

/-- The spans are in order and do not overlap. -/
def ordered (xs : Array Span) : Bool :=
  (List.range (xs.size-1)).all fun i => xs[i]!.1+xs[i]!.2 ≤ xs[i+1]!.1

theorem ordered_le {xs : Array Span} (h : ordered xs = true) {i j : Nat} (lt : i < j) (stop : j < xs.size) :
    xs[i]!.1+xs[i]!.2 ≤ xs[j]!.1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at step
    by_cases eq : i = j
    · rw [eq]; exact step
    · have := ih (by omega) (by omega)
      omega

private def firstNear (xs : Array Span) (a : Nat) : Nat := bisect (fun i => a < xs[i]!.1+xs[i]!.2) xs.size 0 xs.size
private def lastNear (xs : Array Span) (stop : Nat) : Nat := bisect (fun i => stop ≤ xs[i]!.1) xs.size 0 xs.size

/-- The spans that can share a byte with the `n` bytes at `a`. -/
def beside (xs : Array Span) (a n : Nat) : List Span :=
  (xs.extract (firstNear xs a) (lastNear xs (a+n))).toList

/-- All others lie before or after it. -/
theorem beside_spec {xs : Array Span} (h : ordered xs = true) (a n : Nat) {w : Span} (mem : w ∈ xs) :
    w ∈ beside xs a n ∨ w.1+w.2 ≤ a ∨ a+n ≤ w.1 := by
  obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
  have eq : xs[i]! = xs[i] := getElem!_pos xs i lt
  have one := bisect_spec (p := fun i => decide (a < xs[i]!.1+xs[i]!.2)) (n := xs.size) (fuel := xs.size) (lo := 0) (hi := xs.size)
    (fun i j le lt yes => by
      simp only [decide_eq_true_eq] at yes ⊢
      by_cases eq : i = j
      · rwa [← eq]
      · have := ordered_le h (Nat.lt_of_le_of_ne le eq) lt
        omega) (Nat.le_refl _) (Nat.zero_le _) (Nat.le_refl _) (fun i x => by omega) fun i x y => by omega
  have two := bisect_spec (p := fun i => decide (a+n ≤ xs[i]!.1)) (n := xs.size) (fuel := xs.size) (lo := 0) (hi := xs.size)
    (fun i j le lt yes => by
      simp only [decide_eq_true_eq] at yes ⊢
      by_cases eq : i = j
      · rwa [← eq]
      · have := ordered_le h (Nat.lt_of_le_of_ne le eq) lt
        omega) (Nat.le_refl _) (Nat.zero_le _) (Nat.le_refl _) (fun i x => by omega) fun i x y => by omega
  by_cases before : i < firstNear xs a
  · have := one.1 i before
    simp only [decide_eq_false_iff_not,eq] at this
    exact .inr (.inl (by omega))
  by_cases after : lastNear xs (a+n) ≤ i
  · have := two.2 i after lt
    simp only [decide_eq_true_eq,eq] at this
    exact .inr (.inr this)
  · left
    unfold beside
    rw [Array.mem_toList_iff,Array.mem_extract_iff_getElem]
    exact ⟨i-firstNear xs a,by omega,by simp only [show firstNear xs a+(i-firstNear xs a) = i by omega]⟩

/-! ## Rows of the unwinder's table -/

/-- No row starts within the function, judging by the next row alone. -/
def alone (rows : Array Unwind.Row) (code size : Nat) : Bool :=
  let i := Unwind.search rows code rows.size 0 rows.size
  rows.size ≤ i+1 || code+size ≤ rows[i+1]!.1

theorem alone_spec {rows : Array Unwind.Row} (order : Unwind.sorted rows = true) {code size : Nat}
    (hit : (Unwind.lookup rows code).1 = code) (next : alone rows code size = true) :
    ∀ row ∈ rows, row.1 ≤ code ∨ code+size ≤ row.1 := by
  intro row mem
  obtain ⟨j,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
  rw [← getElem!_pos rows j lt]
  simp only [Unwind.lookup] at hit
  by_cases le : j ≤ Unwind.search rows code rows.size 0 rows.size
  · by_cases inside : Unwind.search rows code rows.size 0 rows.size < rows.size
    · exact .inl (hit ▸ Unwind.sorted_le order le inside)
    · -- The search never leaves the table.
      exact absurd (Unwind.search_lt code rows.size 0 rows.size (Nat.le_refl _) (by omega)) inside
  · simp only [alone,Bool.or_eq_true,decide_eq_true_eq] at next
    rcases next with h | h
    · omega
    · exact .inr (Nat.le_trans h (Unwind.sorted_le order (by omega) lt))

/-! ## Compared sections -/

/-- The place of an input section in the file: address, size and atom. -/
abbrev Piece := Nat × Nat × Nat

/-- One ends before the other starts, or both have the same address and size and
`may` share them. -/
def Apart (may : Nat → Bool) (s t : Piece) : Prop :=
  s.1+s.2.1 ≤ t.1 ∨ s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ may s.2.2 = true ∧ may t.2.2 = true

instance (may s t) : Decidable (Apart may s t) := by unfold Apart; infer_instance

def apart (may : Nat → Bool) : List Piece → Bool
  | s::t::rest => decide (Apart may s t) && apart may (t::rest)
  | _ => true

theorem apart_spec {may : Nat → Bool} {ps : List Piece} (h : apart may ps = true) : ps.Pairwise (Apart may) := by
  induction ps with
  | nil => exact .nil
  | cons s rest ih =>
    cases rest with
    | nil => simp
    | cons t rest =>
      simp only [apart,Bool.and_eq_true,decide_eq_true_eq] at h
      have pairs := ih h.2
      refine List.pairwise_cons.mpr ⟨fun u hu => ?_,pairs⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact h.1
      · have next := (List.pairwise_cons.mp pairs).1 u hu
        unfold Apart at *
        rcases h.1 with a | ⟨a,b,c,d⟩ <;> rcases next with e | ⟨e,f,g,i⟩
        · exact .inl (by omega)
        · exact .inl (by omega)
        · exact .inl (by omega)
        · exact .inr ⟨by omega,by omega,c,i⟩

/-! ## Changed bytes of a section -/

/-- Try the row that a search by `key` finds before all others. -/
def anyNear {α : Type} (xs : Array α) (key : α → Nat) (at_ : Nat) (p : α → Bool) : Bool :=
  let i := bisect (fun i => (xs[i]?).any fun x => at_ < key x) xs.size 0 xs.size
  (xs[i-1]?).any p || xs.any p

theorem anyNear_eq {α : Type} (xs : Array α) (key : α → Nat) (at_ : Nat) (p : α → Bool) :
    anyNear xs key at_ p = xs.any p := by
  unfold anyNear
  simp only
  cases h : xs.any p with
  | true => simp
  | false =>
    rw [Bool.or_false]
    rw [Array.any_eq_false'] at h
    cases g : xs[bisect (fun i => (xs[i]?).any fun x => decide (at_ < key x)) xs.size 0 xs.size-1]? with
    | none => rfl
    | some x =>
      have := h x (Array.mem_of_getElem? g)
      simpa using this

end SystemLink.Compare
