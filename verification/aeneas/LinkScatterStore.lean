import LinkScatterOffsets

/-! Each scatter write is in bounds and targets an uninitialized
slot. The destination records earlier rows in the original order,
regardless of repetitions or equal spellings. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Scatter
set_option maxHeartbeats 3000000

variable {α : Type}

def cursor (shard : α → Nat) (xs seen : List α) (i : Nat) :=
  offset shard xs i + (bucket shard seen i).length

def Stored (shard : α → Nat) (xs seen : List α) (buf : List (Option α)) :=
  buf.length = xs.length ∧
    ∀ i k, k < (bucket shard xs i).length →
      buf[offset shard xs i + k]? = some (bucket shard seen i)[k]?

variable {shard : α → Nat} {xs seen rest : List α} {x : α} {buf : List (Option α)}

theorem empty (shard : α → Nat) (xs : List α) :
    Stored shard xs [] (List.replicate xs.length none) := by
  refine ⟨by simp,?_⟩
  intro i k lt
  simp [inside lt,bucket]

theorem room (shard : α → Nat) (split : xs = seen ++ x :: rest) :
    (bucket shard seen (shard x)).length < (bucket shard xs (shard x)).length := by
  rw [split,append]
  simp [bucket]

theorem Stored.unwritten (h : Stored shard xs seen buf) (split : xs = seen ++ x :: rest) :
    buf[cursor shard xs seen (shard x)]? = some none := by
  rw [cursor,h.2 _ _ (room shard split),List.getElem?_eq_none (le_refl _)]

theorem Stored.put (h : Stored shard xs seen buf) (split : xs = seen ++ x :: rest) :
    Stored shard xs (seen ++ [x]) (buf.set (cursor shard xs seen (shard x)) (some x)) := by
  have avail := room shard split
  refine ⟨by simp [h.1],?_⟩
  intro i k lt
  rw [cursor,append]
  by_cases atCell : offset shard xs (shard x) + (bucket shard seen (shard x)).length =
      offset shard xs i + k
  · obtain ⟨rfl,rfl⟩ := separated avail lt atCell
    rw [List.getElem?_set_self (by rw [h.1]; exact inside avail),List.getElem?_append_right le_rfl]
    simp [bucket]
  rw [List.getElem?_set_ne atCell,h.2 _ _ lt]
  by_cases same : shard x = i
  · subst i
    by_cases first : k < (bucket shard seen (shard x)).length
    · rw [List.getElem?_append_left first]
    · have later : (bucket shard seen (shard x)).length < k := by omega
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by
        rw [List.length_append,show bucket shard [x] (shard x) = [x] by simp [bucket]]
        simp only [List.length_cons,List.length_nil]; omega)]
  · simp [bucket,same]

theorem Stored.read (h : Stored shard xs xs buf) (i : Nat) :
    (buf.drop (offset shard xs i)).take (offset shard xs (i+1) - offset shard xs i) =
      (bucket shard xs i).map some := by
  rw [step,Nat.add_sub_cancel_left]
  apply List.ext_getElem?
  intro k
  by_cases live : k < (bucket shard xs i).length
  · simp [live,List.getElem?_drop,h.2 i k live]
  · simp [live]

theorem Stored.full (h : Stored shard xs xs buf) (bound : Bounded shard xs) :
    ∀ k < buf.length, ∃ x, buf[k]? = some (some x) := by
  rw [h.1]
  intro k lt
  obtain ⟨i,n,_,small,rfl⟩ := position bound lt
  exact ⟨_,(h.2 i n small).trans (congrArg some (List.getElem?_eq_getElem small))⟩

end LinkReference.Scatter
