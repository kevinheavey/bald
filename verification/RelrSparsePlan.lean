import RelrSparseIndices

/-! The iterator schedule of the sparse writer, shared by the two Lean
versions. Keep the ordered destinations, including the reverse donor scan. -/
namespace Relr.Sparse
open Dual.Compact
variable {α : Type}

/-- One next() on the reverse iterator and one checked row read per
remaining destination. Early exit is expressed by none. -/
def donate (read : Nat → Option α) : List Nat → List Nat → Option (List (Nat × α))
  | [], _ => some []
  | _ :: _, [] => none
  | j :: js, i :: is => do
    let r ← read i
    let more ← donate read js is
    return (j,r) :: more

def transfer (old coming : List α) (hs : List Nat) (n filled : Nat) :
    Option (List (Nat × α)) := do
  let put := hs.zip coming
  let extra := (List.range' old.length (coming.length - filled)).zip (coming.drop filled)
  let last := (List.range' n (old.length-n)).reverse.filter fun i => !decide (i ∈ hs)
  let remaining := (hs.drop filled).filter fun i => decide (i < n)
  let rest ← donate (fun i => old[i]?) remaining last
  return put ++ extra ++ rest

private theorem donate_exact {read : Nat → Option α} {dest src : List Nat} {rs : List α}
    (reads : src.map read = rs.map some) (balanced : rs.length = dest.length) :
    donate read dest src = some (dest.zip rs) := by
  induction dest generalizing src rs with
  | nil => simp [donate]
  | cons d ds ih =>
    cases rs with
    | nil => simp at balanced
    | cons r rs =>
      cases src with
      | nil => simp at reads
      | cons s ss =>
        simp only [List.map_cons, List.cons.injEq] at reads
        rw [donate, reads.1, ih reads.2 (Nat.succ.inj balanced)]
        rfl

private theorem zip_limit (a : List Nat) (b : List α) :
    let k := min a.length b.length
    a.zip b = (a.take k).zip (b.take k) := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      simp only [List.length_cons, show min (xs.length+1) (ys.length+1) = min xs.length ys.length + 1 by omega, List.zip_cons_cons, List.take_succ_cons]
      rw [← ih]

/-- The enumerate extension and the donation loop never both emit.
This is independent of saturation at the old end of the table. -/
private theorem join (hs : List Nat) (m : Nat) (incoming supply : List α) (filled : Nat)
    (openSlots : filled ≤ hs.length) (arrived : filled ≤ incoming.length)
    (needed : supply.length = hs.length - filled)
    (one : filled = hs.length ∨ filled = incoming.length) :
    (hs.take filled).zip (incoming.take filled) ++ (List.range' m (incoming.length - filled)).zip (incoming.drop filled) ++
      (hs.drop filled).zip supply =
    (hs ++ List.range' m (incoming.length - filled)).zip (incoming ++ supply) := by
  have eq : (hs.take filled).length = (incoming.take filled).length := by
    simp [List.length_take, Nat.min_eq_left openSlots, Nat.min_eq_left arrived]
  have decomp : hs ++ List.range' m (incoming.length - filled) =
      hs.take filled ++ (hs.drop filled ++ List.range' m (incoming.length - filled)) := by
    rw [← List.append_assoc, List.take_append_drop]
  have incomingEq : incoming ++ supply = incoming.take filled ++ (incoming.drop filled ++ supply) := by
    rw [← List.append_assoc, List.take_append_drop]
  rw [decomp, incomingEq, List.zip_append eq, List.append_assoc]
  rcases one with a | a
  · have empty : supply = [] := by cases supply <;> first | rfl | simp at needed; omega
    simp [empty, a]
  · simp [a]

variable (gone : α → Bool)

private theorem difference (m h c : Nat) (ok : h ≤ m) :
    m - h + c - m = c - min h c := by omega

theorem transfer_exact (old coming : List α) :
    let hs := holes gone 0 old
    transfer old coming hs (split gone old coming) (min hs.length coming.length) =
      some (sparse gone old coming) := by
  let hs := holes gone 0 old
  let live := holes gone 0 (front gone old coming)
  let k := min hs.length coming.length
  let n := split gone old coming
  have balance := hole_balance gone old coming
  have eq : n = old.length - hs.length + coming.length := balance.1
  have fit : k ≤ live.length := balance.2.2.1
  have amt : (donors gone old coming).length = live.length - k := balance.2.2.2
  have more : k ≤ coming.length := Nat.min_le_right _ _
  have count : n - old.length = coming.length - k := by
    rw [eq]
    exact difference _ _ _ (by
      have h := holes_length gone old 0
      exact Nat.le.intro h)
  have one : k = live.length ∨ k = coming.length := by
    by_cases lt : n ≤ old.length
    · right
      exact Nat.le_antisymm more (Nat.le_of_sub_eq_zero (count.symm.trans (Nat.sub_eq_zero_of_le lt)))
    · have same : live = hs := by
        change holes gone 0 (old.take n) = hs
        rw [List.take_of_length_le (Nat.le_of_not_ge lt)]
      left
      rw [same]
      exact Nat.min_eq_left (by rw [eq] at lt; omega)
  obtain ⟨first,rest⟩ := remaining gone old n k fit
  have donor := donate_exact (dest := live.drop k) (rs := donors gone old coming)
    (reverse_reads gone old n) (by rw [List.length_drop, amt])
  dsimp only [transfer]
  rw [rest]
  change donate _ ((holes gone 0 (old.take n)).drop k) _ = _ at donor
  rw [donor]
  simp only [Option.bind_eq_bind, Option.bind, Option.pure_def, Option.some.injEq]
  rw [(sparse_exact gone old coming).1, count, zip_limit hs coming, first]
  exact join live old.length coming (donors gone old coming) k fit more amt one

end Relr.Sparse
