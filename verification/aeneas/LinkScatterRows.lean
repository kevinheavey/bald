import LinkKeyNumbering

/-! Counting buckets for a file. The bucket of each nonlocal row
depends on the hash of its spelling, while its position inside the
bucket depends on the earlier rows of that file. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Scatter
set_option maxHeartbeats 2200000

variable {α : Type}

def bucket (shard : α → Nat) (xs : List α) (i : Nat) :=
  xs.filter fun x => shard x == i

def offset (shard : α → Nat) (xs : List α) (i : Nat) :=
  (xs.filter fun x => decide (shard x < i)).length

def Bounded (shard : α → Nat) (xs : List α) : Prop :=
  ∀ x ∈ xs, shard x < 16

variable {shard : α → Nat} {xs ys : List α} {i k : Nat}

theorem offset_zero (shard : α → Nat) (xs : List α) : offset shard xs 0 = 0 := by
  simp [offset]

theorem offset_end (bound : Bounded shard xs) : offset shard xs 16 = xs.length := by
  unfold offset
  rw [List.filter_eq_self.mpr (fun x h => decide_eq_true (bound x h))]

theorem offset_le (shard : α → Nat) (xs : List α) (i : Nat) :
    offset shard xs i ≤ xs.length :=
  List.length_filter_le ..

theorem step (shard : α → Nat) (xs : List α) (i : Nat) :
    offset shard xs (i+1) = offset shard xs i + (bucket shard xs i).length := by
  induction xs with
  | nil => simp [offset,bucket]
  | cons x xs ih =>
    unfold offset bucket at *
    simp only [List.filter_cons,decide_eq_true_eq,beq_iff_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem ordered (shard : α → Nat) (xs : List α) (le : i ≤ k) :
    offset shard xs i ≤ offset shard xs k := by
  induction k,le using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => rw [step]; omega

theorem append (shard : α → Nat) (xs ys : List α) (i : Nat) :
    bucket shard (xs ++ ys) i = bucket shard xs i ++ bucket shard ys i := by
  simp [bucket]

theorem inside (lt : k < (bucket shard xs i).length) :
    offset shard xs i + k < xs.length := by
  have h := offset_le shard xs (i+1)
  rw [step] at h
  omega

theorem separated {j n : Nat}
    (a : k < (bucket shard xs i).length) (b : n < (bucket shard xs j).length)
    (eq : offset shard xs i + k = offset shard xs j + n) : i = j ∧ k = n := by
  rcases Nat.lt_trichotomy i j with lt | same | gt
  · have le := ordered shard xs (show i+1 ≤ j from lt)
    rw [step] at le
    omega
  · subst j
    exact ⟨rfl,Nat.add_left_cancel eq⟩
  · have le := ordered shard xs (show j+1 ≤ i from gt)
    rw [step] at le
    omega

theorem position (bound : Bounded shard xs) (lt : k < xs.length) :
    ∃ i n, i < 16 ∧ n < (bucket shard xs i).length ∧ offset shard xs i + n = k := by
  suffices ∀ j, k < offset shard xs j →
      ∃ i n, i < j ∧ n < (bucket shard xs i).length ∧ offset shard xs i + n = k from
    this 16 (by rw [offset_end bound]; exact lt)
  intro j
  induction j with
  | zero => simp [offset_zero]
  | succ j ih =>
    rw [step]
    intro small
    by_cases low : k < offset shard xs j
    · obtain ⟨i,n,h,rest⟩ := ih low
      exact ⟨i,n,by omega,rest⟩
    · exact ⟨j,k - offset shard xs j,by omega,by omega,by omega⟩

end LinkReference.Scatter
