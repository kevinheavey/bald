import DriverDsoCallerParallel

/-! Execute the measured caller to its exact-key return or its map-reader
cut. Interpret the record closure by its calls, keeping the successful
triple even after its index is used to fetch the optional symbol.
The contents of the closure, scheduling policy and table implementation
are outside this projection. Use the same file, DSO, LLD flag, commons and
table for every call. No statement about work, hashing or unwind paths. -/
namespace DriverDsoCaller
open Relr.Dynamic.Rust

structure Invocation where
  lld : Bool
  refsEmpty : Bool
  threads : Nat
  parallelDsoSeeds : Nat → Nat → Bool

def Invocation.parallel (i : Invocation) (n : Nat) :=
  i.parallelDsoSeeds n i.threads

structure Call where
  hit : Hit
  symbol : Option Nat
  deriving DecidableEq, Repr

def arguments (s : Snapshot) (h : Hit) : Call :=
  ⟨h,s.record h.index⟩

structure State where
  ordered : Bool := false
  n : Nat := 0
  limit : Option Nat := none
  parallel : Bool := false
  count : Nat := 0
  hits : List Hit := []
  current : Option Hit := none
  symbol : Option Nat := none
  calls : List Call := []

/-- A missing limit is distinct from a limit of zero. The branch at bb5
can only reach bb24 before asking for a limit. Capture-only blocks have
no additional effects: the dictionary checks their borrows, field numbers
and operands. Iterator::next consumes one hit even on the last iteration. -/
def machine (checks : Bool) (i : Invocation) (s : Snapshot) : Machine Mir.Op State where
  apply op v := match op with
    | .skip | .refs | .positive | .probeEnv | .parRange | .bind | .consume | .init
    | .tag | .finish | .copied => some v
    | .unordered => some {v with ordered := false}
    | .invert => some {v with ordered := !i.refsEmpty}
    | .capture => some {v with n := s.keyCount}
    | .limit => some {v with limit := some (s.batchNameLimit v.n)}
    | .policy => some {v with parallel := i.parallel v.n}
    | .ceil => some {v with count := (v.n + 1023) / 1024}
    | .collect => do
      let hits ← gather checks s (← v.limit) (List.range v.count)
      return {v with hits}
    | .serial => do
      let hits ← runProbe s (← v.limit) (List.range v.n)
      return {v with hits}
    | .nextHit => some {v with hits := v.hits.tail, current := v.hits.head?}
    | .unpack => v.current.map fun h => {v with symbol := s.record h.index}
    | .record => v.current.map fun h => {v with calls := v.calls ++ [⟨h,v.symbol⟩]}
    | _ => none
  read id v := match id with
    | 6 => some i.lld.toNat
    | 23 => some (decide (0 < v.n)).toNat
    | 28 => some v.parallel.toNat
    | 45 => some v.current.isSome.toNat
    | _ => none

def run (checks : Bool) (i : Invocation) (s : Snapshot) :=
  steps (machine checks i s) Mir.caller

def before (i : Invocation) (s : Snapshot) : State :=
  {ordered := i.lld && !i.refsEmpty, n := s.keyCount}

def first (i : Invocation) := if i.lld then 5 else 4

theorem begin_call (checks : Bool) (i : Invocation) (s : Snapshot) :
    run checks i s (first i) (.pending 0 {}) =
    .pending (if 0 < s.keyCount then 6 else 24) (before i s) := by
  cases i with
  | mk l r t p =>
    cases l <;> by_cases h : 0 < s.keyCount <;>
      simp [first, run, before, steps, tick, jump, machine, Mir.caller, h, Bool.toNat, List.lookup]

theorem bypass (checks : Bool) (i : Invocation) (s : Snapshot) (hz : s.keyCount = 0) :
    run checks i s (first i) (.pending 0 {}) =
    .pending 24 {ordered := i.lld && !i.refsEmpty} := by
  rw [begin_call]; simp [before, hz]

def orderedHits (s : Snapshot) := successes s (List.range s.keyCount)

def atLoop (i : Invocation) (s : Snapshot) : State :=
  {before i s with
   limit := some (s.batchNameLimit s.keyCount)
   parallel := i.parallel s.keyCount
   count := if i.parallel s.keyCount then (s.keyCount + 1023) / 1024 else 0
   hits := orderedHits s}

def toLoop (i : Invocation) (s : Snapshot) := if i.parallel s.keyCount then 10 else 7

theorem routed (checks : Bool) (i : Invocation) (s : Snapshot)
    (cut : LengthCut s) (size : s.keyCount ≤ 2^63 - 1) :
    run checks i s (toLoop i s) (.pending 6 (before i s)) = .pending 17 (atLoop i s) := by
  cases h : i.parallel s.keyCount <;>
    simp [run, toLoop, before, atLoop, steps, tick, jump, machine, Mir.caller, h,
      Bool.toNat, List.lookup, parallel_hits checks s cut size, probe_hits s cut, orderedHits]

private theorem loop (checks : Bool) (i : Invocation) (s : Snapshot) (hits : List Hit)
    (v : State) :
    (stopped (run checks i s (6 * hits.length + 4) (.pending 17 {v with hits}))).map State.calls =
      some (v.calls ++ hits.map (arguments s)) := by
  induction hits generalizing v with
  | nil => rw [List.map_nil, List.append_nil]; rfl
  | cons h rest ih =>
    let w := {v with hits := rest, current := some h, symbol := s.record h.index,
                     calls := v.calls ++ [arguments s h]}
    have step : run checks i s 6 (.pending 17 {v with hits := h :: rest}) =
        .pending 17 {w with hits := rest} := by rfl
    rw [List.length_cons, Nat.mul_succ, show 6 * rest.length + 6 + 4 = 6 + (6 * rest.length + 4) by omega]
    unfold run at step ⊢
    rw [compose, step]
    change (stopped (run checks i s _ _)).map State.calls = _
    rw [ih w]
    simp [w]

def fuel (i : Invocation) (s : Snapshot) :=
  first i + (toLoop i s + (6 * (orderedHits s).length + 4))

/-- At the production call to record, exact equality of every target,
original byte slice, reader-supplied index and copied record, in order. -/
theorem collect_dso_definitions (checks : Bool) (i : Invocation) (s : Snapshot)
    (positive : 0 < s.keyCount) (size : s.keyCount ≤ 2^63 - 1) (cut : LengthCut s) :
    (stopped (run checks i s (fuel i s) (.pending 0 {}))).map State.calls =
      some ((orderedHits s).map (arguments s)) := by
  have start := begin_call checks i s
  rw [ite_eq_left positive] at start
  have route := routed checks i s cut size
  unfold fuel run
  unfold run at start route
  rw [compose, start, compose, route]
  exact loop checks i s (orderedHits s) (atLoop i s)

#print axioms bypass
#print axioms routed
#print axioms collect_dso_definitions
end DriverDsoCaller
