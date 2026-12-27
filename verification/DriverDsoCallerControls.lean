import DriverDsoCallerCapture

/-! Exercise the caller, not just list membership. The small case uses
the unbounded allowance. The large case uses the production policy with
a partial last chunk. These are contracts for the reader and table, not
a claim that a particular ELF file materializes these fixtures. -/
namespace DriverDsoCaller.Controls
open Relr.Dynamic.Rust

def invocation (workers : Nat) : Invocation where
  lld := true
  refsEmpty := false
  threads := workers
  parallelDsoSeeds n w := decide (w > 1 ∧ n ≥ 16384)

def x : Row := ⟨[120], 41⟩
def xy : Row := ⟨[120,121], 7⟩
def aliasKey : Row := ⟨[121], 7⟩
def miss : Row := ⟨[99], 12⟩
def long : Row := ⟨[100,101,102], 13⟩

def sample (n : Nat) : Snapshot where
  keyCount := n
  keyAt j := if j == 0 then x else if j == 1 then miss else if j == 2 then long
    else if j == 3 then aliasKey else if j + 1 == n then xy else miss
  record j := some (100 + j)
  entryByName k := if k = x.key then some 17 else
    if k = xy.key then some 3 else if k = aliasKey.key then some 17 else none
  batchNameLimit count := if count < 8192 then 2^64 - 1 else 2

theorem valid (n : Nat) : LengthCut (sample n) := by
  intro k t h
  simp only [sample] at h ⊢
  split at h
  · subst k; split <;> decide
  · split at h
    · subst k; split <;> decide
    · split at h
      · subst k; split <;> decide
      · contradiction

def calls : List Call :=
  [⟨⟨x,17⟩,some 141⟩, ⟨⟨aliasKey,17⟩,some 107⟩, ⟨⟨xy,3⟩,some 107⟩]

/-- Two keys share an entry ordinal. Two share a symbol index. Neither
is grounds for deduplication. The record indices are intentionally unsorted. -/
theorem serial (checks : Bool) :
    (stopped (run checks (invocation 1) (sample 5) (fuel (invocation 1) (sample 5))
      (.pending 0 {}))).map State.calls = some calls := by
  rw [collect_dso_definitions _ _ _ (by decide) (by decide) (valid 5)]
  decide +kernel

theorem order_matters :
    (orderedHits (sample 5)).map (arguments (sample 5)) ≠ calls.reverse ∧
    (orderedHits (sample 5)).map (arguments (sample 5)) ≠ calls.dropLast := by
  decide +kernel

def large := sample 16385

theorem parallel (checks : Bool) :
    (invocation 2).parallel large.keyCount = true ∧
    (invocation 1).parallel large.keyCount = false ∧
    runChunk checks large 2 16 = some [⟨xy,3⟩] ∧
    (stopped (run checks (invocation 2) large (fuel (invocation 2) large)
      (.pending 0 {}))).map State.calls = some ((orderedHits large).map (arguments large)) := by
  refine ⟨by decide, by decide, ?_, collect_dso_definitions _ _ _ (by decide) (by decide) (valid _)⟩
  have h := worker_hits checks large (valid _) (by decide) 16 (by decide)
  exact h.trans (by decide +kernel)

/-- At equality the strict mutant loses a real lookup hit. An overlong
miss skips the lookup entirely, while an allowed miss still calls it. -/
theorem threshold :
    large.entryByName xy.key = some 3 ∧ xy.key.length = large.batchNameLimit large.keyCount ∧
    callback large 2 [] xy = some [⟨xy,3⟩] ∧
    callback large 2 [] xy Mir.strict = some [] ∧
    steps (visitMachine large 2 long) Mir.visit 1 (.pending 0 {hits := []}) =
      .pending 4 {hits := []} ∧
    steps (visitMachine large 2 miss) Mir.visit 1 (.pending 0 {hits := []}) =
      .pending 1 {hits := [], allowed := true} := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A narrower allowance from a different table cannot be substituted. -/
theorem stale :
    ¬ LengthCut {large with batchNameLimit := fun _ => 1} ∧
    callback large 1 [] xy ≠ callback large 2 [] xy := by
  constructor
  · intro bad
    have h := bad xy.key 3 rfl
    exact (by decide : ¬ (2 ≤ 1)) h
  · decide +kernel

/-- No limit at all on the map-reader branch. A zero reply on the
positive branch is different and permits precisely empty keys. -/
theorem bypasses (checks : Bool) :
    run checks (invocation 2) (sample 0) 5 (.pending 0 {}) =
      .pending 24 {ordered := true} ∧
    (sample 5).batchNameLimit 5 = 2^64 - 1 ∧
    callback large 0 [] x = some [] ∧
    callback {large with entryByName := fun _ => some 1} 0 [] ⟨[],23⟩ =
      some [⟨⟨[],23⟩,1⟩] := by
  exact ⟨bypass checks (invocation 2) (sample 0) rfl,rfl,rfl,rfl⟩

/-- Limit and lookup are unchanged, but switching record snapshots
between probing and replay changes the observed symbol. -/
theorem other_reader :
    let changed := {sample 5 with record := fun j => some (101 + j)}
    LengthCut changed ∧ orderedHits changed = orderedHits (sample 5) ∧
      (orderedHits changed).map (arguments changed) ≠ calls := by
  exact ⟨valid 5,rfl,by decide +kernel⟩

#print axioms bypasses
#print axioms other_reader
#print axioms valid
#print axioms serial
#print axioms parallel
#print axioms threshold
#print axioms stale
#print axioms order_matters
end DriverDsoCaller.Controls
