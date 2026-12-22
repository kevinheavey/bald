import CoreLink

/-! Give pieces their addresses. A span is a start and a size. -/
namespace CoreLink.Layout

/-- The first multiple of `a` from `n` up. An alignment of zero asks for
nothing. -/
def alignUp (n a : Nat) : Nat := if a = 0 then n else (n+a-1)/a*a

theorem le_alignUp (n a : Nat) : n ≤ alignUp n a := by
  unfold alignUp
  split
  · exact Nat.le_refl _
  · have := Nat.div_add_mod (n+a-1) a
    have := Nat.mod_lt (n+a-1) (y := a) (by omega)
    have := Nat.mul_comm a ((n+a-1)/a)
    omega

theorem alignUp_dvd {n a : Nat} (pos : 0 < a) : a ∣ alignUp n a := by
  unfold alignUp
  rw [ite_eq_right (by omega)]
  exact Nat.dvd_mul_left _ _

/-- No more padding than the alignment needs. -/
theorem alignUp_lt {n a : Nat} (pos : 0 < a) : alignUp n a < n+a := by
  unfold alignUp
  rw [ite_eq_right (by omega)]
  have := Nat.div_mul_le_self (n+a-1) a
  omega

/-- Place pieces of the given sizes and alignments one after another,
starting at `low`. -/
def place (low : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (size,align)::rest =>
    let start := alignUp low align
    (start,size) :: place (start+size) rest

/-- The end of the last span. -/
def stop (low : Nat) (spans : List (Nat × Nat)) : Nat := (spans.getLast?.map fun s => s.1+s.2).getD low

/-- Spans in order from `low`, without overlap. -/
def separate : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | low, (a,n)::rest => low ≤ a && separate (a+n) rest

theorem separate_apart {spans : List (Nat × Nat)} : ∀ {low : Nat}, separate low spans = true →
    (∀ s ∈ spans, low ≤ s.1) ∧ spans.Pairwise fun s t => s.1+s.2 ≤ t.1 := by
  induction spans with
  | nil => intro low _; exact ⟨by simp,.nil⟩
  | cons s rest ih =>
    intro low h
    obtain ⟨a,n⟩ := s
    simp only [separate,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨far,pairs⟩ := ih h.2
    refine ⟨?_,List.pairwise_cons.mpr ⟨far,pairs⟩⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.1
    · have := far t ht
      omega

theorem place_separate (low : Nat) (pieces : List (Nat × Nat)) : separate low (place low pieces) = true := by
  induction pieces generalizing low with
  | nil => rfl
  | cons p rest ih =>
    simp only [place,separate,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨le_alignUp _ _,ih _⟩

theorem place_length (low : Nat) (pieces : List (Nat × Nat)) : (place low pieces).length = pieces.length := by
  induction pieces generalizing low with
  | nil => rfl
  | cons p rest ih => simp [place,ih]

/-- Each piece gets a span of its size at a multiple of its alignment. -/
theorem place_exact {low : Nat} {pieces : List (Nat × Nat)} {i : Nat} {p s : Nat × Nat}
    (piece : pieces[i]? = some p) (span : (place low pieces)[i]? = some s) : s.2 = p.1 ∧ (0 < p.2 → p.2 ∣ s.1) := by
  induction pieces generalizing low i with
  | nil => cases piece
  | cons q rest ih =>
    cases i with
    | zero => cases piece; cases span; exact ⟨rfl,alignUp_dvd⟩
    | succ i => exact ih piece span

end CoreLink.Layout
