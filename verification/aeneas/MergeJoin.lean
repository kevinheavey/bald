import MergeBucket

/-! Counting fragments in a scan that was made in parts. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
open bald_layout_bin_merge_core
variable {σ : Type} [Foreign σ]

theorem before_le (g : FragStage → Nat) (st : List FragStage) (s : Nat) : ∀ k, before g st s k ≤ k
  | 0 => le_refl _
  | k+1 => by
    simp only [before]
    have := before_le g st s k
    cases st[k]? with
    | none => simp only [Nat.add_zero]; omega
    | some f => dsimp only; split <;> omega

theorem before_append (g : FragStage → Nat) (a b : List FragStage) (s : Nat) : ∀ k, before g (a ++ b) s (a.length + k) =
    before g a s a.length + before g b s k
  | 0 => by
    have go : ∀ k, k ≤ a.length → before g (a ++ b) s k = before g a s k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro le
        simp only [before]
        rw [ih (by omega),List.getElem?_append_left (by omega)]
    exact go _ (le_refl _)
  | k+1 => by
    rw [← Nat.add_assoc]
    simp only [before]
    rw [before_append g a b s k,List.getElem?_append_right (by omega),show a.length + k - a.length = k by omega]
    omega

theorem before_left (g : FragStage → Nat) (a b : List FragStage) (s : Nat) {k : Nat} (le : k ≤ a.length) :
    before g (a ++ b) s k = before g a s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [before]
    rw [ih (by omega),List.getElem?_append_left (by omega)]

theorem before_lt' {g : FragStage → Nat} {st : List FragStage} {k : Nat} {f : FragStage} (at_ : st[k]? = some f) :
    before g st (g f) k < before g st (g f) st.length := by
  have := before_mono g st (g f) (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp at_).1)
  rw [before_step at_] at this
  simp at this
  omega

/-- Every fragment is in one of the shards. -/
theorem below_every {g : FragStage → Nat} {st : List FragStage} {n : Nat} (less : ∀ f ∈ st, g f < n) : below g st st.length n = st.length := by
  have go : ∀ k, k ≤ st.length → below g st k n = k := by
    intro k
    induction k with
    | zero =>
      intro _
      induction n with
      | zero => rfl
      | succ n ih => exact Nat.le_zero.mp (below_all g st _ 0 (Nat.zero_le _))
    | succ k ih =>
      intro le
      rw [below_step (List.getElem?_eq_getElem le) n,ih (by omega),ite_eq_left (less _ (List.getElem_mem _))]
  exact go _ (le_refl _)

theorem start_left (a b : List FragStage) {k : Nat} (le : k ≤ a.length) : startOf (a ++ b) k = startOf a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [startOf]
    rw [ih (by omega),List.getElem?_append_left (by omega)]

theorem start_right (a b : List FragStage) : ∀ k, startOf (a ++ b) (a.length + k) = startOf a a.length + startOf b k
  | 0 => by
    have go : ∀ k, k ≤ a.length → startOf (a ++ b) k = startOf a k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro le
        simp only [startOf]
        rw [ih (by omega),List.getElem?_append_left (by omega)]
    exact go _ (le_refl _)
  | k+1 => by
    rw [← Nat.add_assoc]
    simp only [startOf]
    rw [start_right a b k,List.getElem?_append_right (by omega),show a.length + k - a.length = k by omega]
    omega

theorem longs_right (a b : List FragStage) : ∀ k, longs (a ++ b) (a.length + k) = longs a a.length ++
    (longs b k).map fun p => (startOf a a.length + p.1,p.2)
  | 0 => by
    have go : ∀ k, k ≤ a.length → longs (a ++ b) k = longs a k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro le
        have same : startOf (a ++ b) k = startOf a k := by
          have starts : ∀ k, k ≤ a.length → startOf (a ++ b) k = startOf a k := by
            intro k
            induction k with
            | zero => intro _; rfl
            | succ k ih =>
              intro le
              simp only [startOf]
              rw [ih (by omega),List.getElem?_append_left (by omega)]
          exact starts k (by omega)
        simp only [longs]
        rw [ih (by omega),same,List.getElem?_append_left (by omega)]
    simpa [longs] using go _ (le_refl _)
  | k+1 => by
    rw [← Nat.add_assoc]
    simp only [longs]
    rw [longs_right a b k,start_right,List.getElem?_append_right (by omega),show a.length + k - a.length = k by omega]
    cases b[k]? with
    | none => simp
    | some f => simp only [List.map_append,List.append_assoc]; split <;> simp

#print axioms longs_right
end bald_layout_bin_merge_dedup
