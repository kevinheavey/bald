import Reframe

/-! The source spans can have arbitrary lengths, including zero. Their
destinations and payload boundaries have no bearing on selection. -/
open Aeneas Aeneas.Std Result reframe
namespace Wasm.Reframe

def Ordered (xs : List Section) :=
  (∀ s ∈ xs, s.old.start.val ≤ s.old.end.val) ∧
    xs.Pairwise fun a b => a.old.end.val ≤ b.old.start.val

def hit (q : OldOffset) (s : Section) :=
  decide (s.old.start.val ≤ q.val ∧ q.val < s.old.end.val)

def started (q : OldOffset) (s : Section) := decide (s.old.start.val ≤ q.val)

theorem Ordered.tail {s : Section} {xs : List Section} (ok : Ordered (s::xs)) :
    Ordered xs :=
  ⟨fun x mem => ok.1 x (List.mem_cons_of_mem _ mem), (List.pairwise_cons.mp ok.2).2⟩

theorem Ordered.early {s : Section} {xs : List Section} (ok : Ordered (s::xs))
    (q : OldOffset) (early : q.val < s.old.end.val) : xs.find? (hit q) = none := by
  rw [List.find?_eq_none]
  intro x mem
  have lt := Nat.lt_of_lt_of_le early ((List.pairwise_cons.mp ok.2).1 x mem)
  simp [hit,Nat.not_le.mpr lt]

/-- The first unexpired span may still start after the query. In this
case no later span can contain it either. -/
theorem boundary (xs : List Section) (ok : Ordered xs) (q : OldOffset) :
    ∃ k, k ≤ xs.length ∧
      (∀ i (hi : i < xs.length), xs[i].old.end.val ≤ q.val ↔ i < k) ∧
      xs[k]?.filter (started q) = xs.find? (hit q) := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons s xs ih =>
    by_cases past : s.old.end.val ≤ q.val
    · obtain ⟨k,size,all,eq⟩ := ih ok.tail
      refine ⟨k+1,by simpa,?_,?_⟩
      · intro i hi
        cases i with
        | zero => simp [past]
        | succ j => simpa using all j (by simpa using hi)
      · have skip : hit q s = false := by simp [hit,Nat.not_lt.mpr past]
        simpa [List.find?_cons,skip] using eq
    · have early := Nat.lt_of_not_ge past
      refine ⟨0,Nat.zero_le _,?_,?_⟩
      · intro i hi
        cases i with
        | zero => simp [past]
        | succ j =>
          have size : j < xs.length := by simpa using hi
          have mem := List.getElem_mem size
          have le := (List.pairwise_cons.mp ok.2).1 _ mem
          have lt := Nat.lt_of_lt_of_le early (Nat.le_trans le (ok.tail.1 _ mem))
          simp [Nat.not_le.mpr lt]
      · rw [List.find?_cons,ok.early q early]
        by_cases start : s.old.start.val ≤ q.val <;>
          simp [Option.filter,started,hit,early,start]

end Wasm.Reframe
