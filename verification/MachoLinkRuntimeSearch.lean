import CoreLink

/-! The bisection that libunwind uses in `__unwind_info`, and checks that
carry their proofs. -/
namespace MachoLink.Runtime
open CoreLink

/-- Check every number below `n`. -/
def needBelow (n : Nat) (p : Nat → Prop) [DecidablePred p] (reason : Nat → String) :
    Result (PLift (∀ i, i < n → p i)) :=
  if h : (List.range n).all (fun i => decide (p i)) = true then
    .ok ⟨fun i lt => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr lt))⟩
  else .error (reason (((List.range n).find? fun i => !decide (p i)).getD 0))

/-- Whether each member of the first list has a partner in the second. The
partners come in the same order, so one pass finds them. -/
def matched (ok : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => if ok a b then matched ok as (b :: bs) else matched ok (a :: as) bs
termination_by as bs => as.length+bs.length

theorem matched_mem {ok : α → β → Bool} : ∀ as bs, matched ok as bs = true → ∀ a ∈ as, ∃ b ∈ bs, ok a b = true
  | [], _, _, _, mem => by cases mem
  | _ :: _, [], h, _, _ => by simp [matched] at h
  | a :: as, b :: bs, h, x, mem => by
    unfold matched at h
    split at h
    · rename_i hit
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨b,List.mem_cons_self,hit⟩
      · exact matched_mem as (b :: bs) h x mem
    · obtain ⟨c,mem,hit⟩ := matched_mem (a :: as) bs h x mem
      exact ⟨c,List.mem_cons_of_mem _ mem,hit⟩
termination_by as bs => as.length+bs.length

/-- The first member that `matched` finds no partner for, to name in an error. -/
def unmatched (ok : α → β → Bool) : List α → List β → Option α
  | [], _ => none
  | a :: _, [] => some a
  | a :: as, b :: bs => if ok a b then unmatched ok as (b :: bs) else unmatched ok (a :: as) bs
termination_by as bs => as.length+bs.length

def increasing : List Nat → Bool
  | a :: b :: rest => a < b && increasing (b :: rest)
  | _ => true

theorem increasing_pairwise : ∀ xs, increasing xs = true → xs.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
    have tail := increasing_pairwise (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨fun c mem => ?_,tail⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp tail).1 c mem)

/-- The last key at or below `q`, where `last` is the last position. -/
def bisect (key : Nat → Nat) (q last : Nat) : Nat → Nat → Nat → Nat
  | 0, low, _ => low
  | fuel+1, low, high =>
    if low < high then
      let mid := (low+high)/2
      if key mid ≤ q then
        if mid = last ∨ q < key (mid+1) then mid else bisect key q last fuel (mid+1) high
      else bisect key q last fuel low mid
    else low

theorem ascending {key : Nat → Nat} {last : Nat} (step : ∀ i, i < last → key i ≤ key (i+1))
    {i j : Nat} (le : i ≤ j) (stop : j ≤ last) : key i ≤ key j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (step j (by omega))

/-- Bisection finds the only position whose range holds `q`. -/
theorem bisect_eq {key : Nat → Nat} {last q i : Nat} (step : ∀ i, i < last → key i ≤ key (i+1))
    (low : key i ≤ q) (high : i = last ∨ q < key (i+1)) (le : i ≤ last) :
    ∀ fuel lo hi, hi-lo ≤ fuel → lo ≤ i → i < hi → hi ≤ last+1 → bisect key q last fuel lo hi = i := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro lo hi enough a b c
    unfold bisect
    rw [ite_eq_left (by omega)]
    simp only
    rcases Nat.lt_trichotomy ((lo+hi)/2) i with lt | eq | gt
    · have one := ascending step (Nat.le_of_lt lt) le
      have two := ascending step (show (lo+hi)/2+1 ≤ i from lt) le
      rw [ite_eq_left (by omega),ite_eq_right (by omega)]
      exact ih _ _ (by omega) (by omega) b c
    · rw [eq,ite_eq_left low,ite_eq_left high]
    · have one := ascending step (show i+1 ≤ (lo+hi)/2 from gt) (by omega)
      rw [ite_eq_right (by omega)]
      exact ih _ _ (by omega) a gt (by omega)

/-- Everything before the position that a bisection finds is at or below `q`. -/
theorem bisect_below {key : Nat → Nat} {last q : Nat} (step : ∀ i j, i ≤ j → j ≤ last → key i ≤ key j) :
    ∀ fuel lo hi, hi ≤ last+1 → (∀ k < lo, key k ≤ q) → ∀ k < bisect key q last fuel lo hi, key k ≤ q := by
  intro fuel
  induction fuel with
  | zero => intro lo hi _ h; exact h
  | succ fuel ih =>
    intro lo hi top h
    unfold bisect
    split
    · dsimp only
      split
      · next low =>
        have all : ∀ k < (lo+hi)/2+1, key k ≤ q := fun k lt =>
          Nat.le_trans (step k ((lo+hi)/2) (by omega) (by omega)) low
        split
        · exact fun k lt => all k (by omega)
        · exact ih _ _ top all
      · exact ih _ _ (by omega) h
    · exact h

/-- The position of an exact key, or none. -/
def exact_ (key : Nat → Nat) (q : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, low, high =>
    if low < high then
      let mid := (low+high)/2
      if key mid = q then some mid
      else if key mid < q then exact_ key q fuel (mid+1) high
      else exact_ key q fuel low mid
    else none

end MachoLink.Runtime
