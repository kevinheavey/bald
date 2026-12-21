import LinkScatterOffsets

/-! The first metadata walk increments the count of the selected
shard, independent of whether the distinct-name sketch is enabled.
All increments and array indices are checked in the replay. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Scatter
set_option maxHeartbeats 2800000

variable {α : Type}

def bump (c : Counts) (s : Nat) : Result Counts := do
  match c.val[s]? with
  | none => fail .arrayOutOfBounds
  | some p =>
    let next ← p + 1#u32
    ok (Std.Array.from (c.val.set s next) (by simp))

def tally (shard : α → Nat) (xs : List α) := xs.foldlM (fun c x => bump c (shard x))
  (Std.Array.repeat 16#usize 0#u32)

variable {shard : α → Nat} {xs seen rest : List α} {x : α}

theorem counts_at (shard : α → Nat) (xs : List α) {i : Nat} (lt : i < 16) :
    (counts shard xs).val[i]? = some (Keys.narrow (bucket shard xs i).length) := by
  simp [counts,lt]

theorem bump_count (fit : seen.length + 1 < 2^32) (small : shard x < 16) :
    bump (counts shard seen) (shard x) = ok (counts shard (seen ++ [x])) := by
  let m := (bucket shard seen (shard x)).length
  have le : m ≤ seen.length := List.length_filter_le ..
  have inc : Keys.narrow m + 1#u32 = ok (Keys.narrow (m+1)) := by
    apply Keys.add
    rw [Keys.narrow_val (by omega),Keys.narrow_val (by omega)]
    rfl
  rw [bump,counts_at _ _ small]
  change (do
    let next ← Keys.narrow m + 1#u32
    ok (Std.Array.from ((counts shard seen).val.set (shard x) next) (by simp) : Counts)) = _
  rw [inc,bind_tc_ok,ok.injEq]
  unfold m
  apply Std.Array.ext
  apply List.ext_getElem?
  intro i
  rw [Std.Array.from_val]
  by_cases eq : shard x = i
  · subst i
    rw [List.getElem?_set_self (by simp [counts,small]),counts_at _ _ small,append]
    simp [bucket]
  · rw [List.getElem?_set_ne eq]
    by_cases live : i < 16
    · rw [counts_at _ _ live,counts_at _ _ live,append]
      simp [bucket,eq]
    · rw [List.getElem?_eq_none (by simp [counts]; omega),
        List.getElem?_eq_none (by simp [counts]; omega)]

theorem tallied (fit : xs.length < 2^32) (bound : Bounded shard xs) :
    tally shard xs = ok (counts shard xs) := by
  suffices ∀ (seen rest : List α), xs = seen ++ rest →
      rest.foldlM (fun c x => bump c (shard x)) (counts shard seen) = ok (counts shard xs) by
    have zero : counts shard [] = Std.Array.repeat 16#usize 0#u32 := rfl
    rw [tally,← zero]
    exact this [] xs rfl
  intro seen rest
  induction rest generalizing seen with
  | nil =>
    intro split
    simp [split]
    rfl
  | cons x rest ih =>
    intro split
    have small := bound x (by rw [split]; simp)
    have size : seen.length + 1 < 2^32 := by
      rw [split,List.length_append,List.length_cons] at fit
      omega
    rw [List.foldlM_cons,bump_count size small,bind_tc_ok]
    exact ih (seen ++ [x]) (by simp [split])

end LinkReference.Scatter
