import DriverShardPrepScatter

/-! Symbol projection of the small no-wrap branch of resolve_phase1.
count_shards increments a counter per FileRows.counted, shard_offsets scans
those counters, and scatter bumps the cursor before storing FileRows.next's
original symbol. Key slots, sketches and empty bits do not feed these writes.
The caller still owes agreement of the native worker with these steps. -/
namespace LinkReference.Equivalence.DriverCallerGather
open DriverShardPrep (Scatter Writes)

abbrev Counters := Nat → Nat
abbrev Symbols := Nat → Option Nat

def bump (c : Counters) (t : Nat) : Counters :=
  fun s => if t = s then c s + 1 else c s

def offsets (counts : Counters) : Counters
  | 0 => 0
  | s+1 => offsets counts s + counts s

def scatter (first : Nat) (cursor : Counters) (old : Symbols) : List Nat → Symbols
  | [] => old
  | t::ts => scatter (first+1) (bump cursor t)
      (fun k => if k = cursor t then some first else old k) ts

def collect (first : Nat) (routes : List Nat) (old : Symbols) : Scatter :=
  let start := offsets (routes.foldl bump (fun _ => 0))
  ⟨start, scatter first start old routes⟩

private def hits (xs : List Nat) (s : Nat) := (xs.filter (· == s)).length

private theorem counted (xs : List Nat) (c : Counters) (s : Nat) :
    xs.foldl bump c s = c s + hits xs s := by
  induction xs generalizing c with
  | nil => simp [hits]
  | cons t ts ih =>
    rw [List.foldl_cons,ih]
    by_cases h : t = s <;> simp [bump,h,hits] <;> omega

private def Apart (c : Counters) (xs : List Nat) :=
  ∀ s t, s < t → c s + hits xs s ≤ c t

private theorem initial (xs : List Nat) :
    Apart (offsets (xs.foldl bump (fun _ => 0))) xs := by
  intro s t lt
  induction t with
  | zero => omega
  | succ t ih =>
    rw [offsets]
    by_cases eq : t = s
    · subst t
      simp [counted]
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

private theorem endPos (c : Counters) (t : Nat) (ts : List Nat) (s : Nat) :
    bump c t s + hits ts s = c s + hits (t::ts) s := by
  by_cases h : t = s <;> simp [bump,h,hits] <;> omega

private theorem advance {c : Counters} {t : Nat} {ts : List Nat}
    (h : Apart c (t::ts)) : Apart (bump c t) ts := by
  intro s u lt
  rw [endPos]
  exact Nat.le_trans (h s u lt) (by unfold bump; split <;> omega)

/-- A write in one shard cannot be overwritten by a later row, even when
the adjacent shards have empty intervals. -/
private theorem untouched (xs : List Nat) (first k : Nat) (c : Counters) (old : Symbols)
    (free : ∀ s, k < c s ∨ c s + hits xs s ≤ k) :
    scatter first c old xs k = old k := by
  induction xs generalizing first c old with
  | nil => rfl
  | cons t ts ih =>
    have ne : k ≠ c t := by
      have f := free t
      simp [hits] at f
      omega
    rw [scatter,ih,ite_eq_right ne]
    intro s
    rw [endPos]
    exact (free s).imp_left fun lt => by unfold bump; split <;> omega

private theorem stored (xs : List Nat) (first : Nat) (c : Counters) (old : Symbols)
    (h : Apart c xs) (i s : Nat) (row : xs[i]? = some s) :
    scatter first c old xs (c s + hits (xs.take i) s) = some (first+i) := by
  induction xs generalizing first c old i with
  | nil => simp at row
  | cons t ts ih =>
    cases i with
    | zero =>
      cases Option.some.inj row
      simp only [List.take_zero,show hits [] s = 0 from rfl,Nat.add_zero,scatter]
      rw [untouched,ite_eq_left rfl]
      intro u
      rw [endPos]
      rcases Nat.lt_trichotomy s u with lt | eq | gt
      · have b := h s u lt
        simp [hits] at b
        left
        simp [bump,Nat.ne_of_lt lt]
        omega
      · subst u
        simp [bump]
      · exact Or.inr (h u s gt)
    | succ i =>
      rw [scatter,List.take_succ_cons,← endPos,ih _ _ _ (advance h) i row]
      congr 1
      omega

theorem writes (first : Nat) (xs : List Nat) (old : Symbols) :
    Writes (collect first xs old) first xs := by
  constructor
  · intro s _
    simp [collect,offsets,counted,hits]
  · exact stored xs first _ old (initial xs)

#print axioms writes
end LinkReference.Equivalence.DriverCallerGather
