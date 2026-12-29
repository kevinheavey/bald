import DriverCallerGatherSteps

/-! Local transitions on projected arrays. Extend the arrays by arbitrary
unchanged cells outside the native storage. No requirement on the initial
contents of sorted. In particular a zero-filled buffer cannot provide
evidence for a missing store. -/
namespace LinkReference.Equivalence.DriverCallerGather
open DriverShardPrep (Scatter Writes)

/-- Observe one successful FileRows.next and the two writes in scatter.
The cursor is read before the increment. Only the symbol field of Occ
is retained, so this covers both branches of keyed_row. -/
inductive Stores : Nat → List Nat → Counters → Symbols → Symbols → Prop
  | done {first c old} : Stores first [] c old old
  | step {first t ts c old next sorted out}
      (cursor : next t = c t + 1)
      (others : ∀ s, t ≠ s → next s = c s)
      (put : sorted (c t) = some first)
      (keep : ∀ k, k ≠ c t → sorted k = old k)
      (tail : Stores (first+1) ts next sorted out) :
      Stores first (t::ts) c old out

theorem Stores.result {first xs c old out} (run : Stores first xs c old out) :
    out = scatter first c old xs := by
  induction run with
  | done => rfl
  | @step first t ts c old next sorted out cursor others put keep _ ih =>
    have cur : next = bump c t := by
      funext s
      unfold bump
      split
      · subst s; exact cursor
      · exact others s ‹_›
    have store : sorted = fun k => if k = c t then some first else old k := by
      funext k
      split
      · subst k; exact put
      · exact keep k ‹_›
    rw [ih,cur,store,scatter]

/-- count_shards and shard_offsets at the two boundaries of scatter.
The seventeenth offset is consumed by the last shard. -/
structure Trace (out : Scatter) (first : Nat) (routes : List Nat) : Prop where
  zero : out.offset 0 = 0
  scan : ∀ s < 16, out.offset (s+1) =
    out.offset s + routes.foldl bump (fun _ => 0) s
  loop : ∃ old, Stores first routes out.offset old out.symbol

private theorem agree {xs : List Nat} {c d : Counters}
    (small : ∀ t ∈ xs, t < 16) (same : ∀ s < 16, c s = d s)
    (first : Nat) (old : Symbols) :
    scatter first c old xs = scatter first d old xs := by
  induction xs generalizing first c d old with
  | nil => rfl
  | cons t ts ih =>
    rw [scatter,scatter,same t (small t (.head _))]
    apply ih (fun s mem => small s (.tail _ mem))
    intro s lt
    simp [bump,same s lt]

theorem Trace.writes {out first routes} (h : Trace out first routes)
    (small : ∀ t ∈ routes, t < 16) : Writes out first routes := by
  obtain ⟨old,stores⟩ := h.loop
  let ref := collect first routes old
  have eq : ∀ s ≤ 16, out.offset s = ref.offset s := by
    intro s hs
    induction s with
    | zero => exact h.zero
    | succ s ih =>
      rw [h.scan s hs,ih (by omega)]
      rfl
  have sym : out.symbol = ref.symbol :=
    stores.result.trans (agree small (fun s lt => eq s (Nat.le_of_lt lt)) first old)
  have w := DriverCallerGather.writes first routes old
  constructor
  · intro s lt
    rw [eq (s+1) lt,eq s (Nat.le_of_lt lt)]
    exact w.count s lt
  · intro i s hit
    rw [sym,eq s (Nat.le_of_lt (small s (List.mem_of_getElem? hit)))]
    exact w.put i s hit

#print axioms Stores.result
#print axioms Trace.writes
end LinkReference.Equivalence.DriverCallerGather
