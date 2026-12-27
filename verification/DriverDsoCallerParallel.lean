import DriverDsoCallerProbe

/-! Execute the flat_map_iter closure, including the three checked
operations or their wrapping counterparts. The scheduler contract is
standard ordered collection on the indexed range: one returned Vec per
chunk in range order, concatenated without permuting its elements.
Completion order need not be range order. No short-circuit cancellation
is used by this collect. Faults and incomplete calls are not successes. -/
namespace DriverDsoCaller
open Relr.Dynamic.Rust

structure Bounds where
  start : Nat := 0
  add : Nat := 0
  upper : Nat := 0
  hits : List Hit := []

def worker (s : Snapshot) (limit c : Nat) : Machine Mir.Op Bounds where
  apply op b := match op with
    | .start => if c * 1024 < 2^64 then some {b with start := c * 1024} else none
    | .addOne => if c + 1 < 2^64 then some {b with add := c + 1} else none
    | .multiply =>
      if b.add * 1024 < 2^64 then some {b with upper := b.add * 1024} else none
    | .clamp => some {b with upper := min s.keyCount b.upper}
    | .wrapping =>
      some {b with start := c * 1024 % 2^64, upper := min s.keyCount (((c + 1) % 2^64) * 1024 % 2^64)}
    | .invoke =>
      (runProbe s limit (List.range' b.start (b.upper - b.start))).map fun hits => {b with hits}
    | .skip => some b
    | _ => none
  read _ _ := none

def runChunk (checks : Bool) (s : Snapshot) (limit c : Nat) : Option (List Hit) :=
  (stopped (steps (worker s limit c) (Mir.split checks) 6 (.pending 0 {}))).map Bounds.hits

theorem worker_hits (checks : Bool) (s : Snapshot) (cut : LengthCut s)
    (size : s.keyCount ≤ 2^63 - 1) (c : Nat) (hc : c < (s.keyCount + 1023) / 1024) :
    runChunk checks s (s.batchNameLimit s.keyCount) c =
      some (successes s (chunk s.keyCount c)) := by
  have ⟨_,ha,hm⟩ := chunk_bounds size hc
  have hs : c * 1024 < 2^64 := Nat.lt_trans (chunk_bounds size hc).1 (Nat.lt_of_le_of_lt size (by decide))
  cases checks <;>
    simp [runChunk, Mir.split, Mir.checked, Mir.unchecked, steps, tick, worker, jump, hs, ha, hm,
      Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hm, probe_hits s cut, chunk, stopped]

/-- Rayon flat_map_iter and collect on the successful normal path. -/
def gather (checks : Bool) (s : Snapshot) (limit : Nat) (cs : List Nat) :=
  (cs.mapM (runChunk checks s limit)).map List.flatten

private theorem gathered (checks : Bool) (s : Snapshot) (cut : LengthCut s)
    (size : s.keyCount ≤ 2^63 - 1) (cs : List Nat)
    (valid : ∀ c ∈ cs, c < (s.keyCount + 1023) / 1024) :
    cs.mapM (runChunk checks s (s.batchNameLimit s.keyCount)) =
      some (cs.map fun c => successes s (chunk s.keyCount c)) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp [List.mapM_cons, worker_hits checks s cut size c (valid c (by simp)),
      ih (fun i h => valid i (by simp [h]))]

private theorem concat (s : Snapshot) (cs : List Nat) :
    (cs.map fun c => successes s (chunk s.keyCount c)).flatten =
      successes s (cs.flatMap (chunk s.keyCount)) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    rw [List.map_cons, List.flatten_cons, ih, List.flatMap_cons]
    exact (List.filterMap_append).symm

theorem parallel_hits (checks : Bool) (s : Snapshot) (cut : LengthCut s)
    (size : s.keyCount ≤ 2^63 - 1) :
    gather checks s (s.batchNameLimit s.keyCount) (List.range ((s.keyCount + 1023) / 1024)) =
      some (successes s (List.range s.keyCount)) := by
  unfold gather
  rw [gathered checks s cut size _ (fun _ h => List.mem_range.mp h)]
  simp [concat, chunks]

#print axioms worker_hits
#print axioms parallel_hits
end DriverDsoCaller
