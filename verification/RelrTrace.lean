import RelrDecisions

/-!
Replay the Rust trace one operation at a time. The previous *Lean* image
feeds the next request. The Rust bytes and observations never seed the
reference state, including after a refusal.
-/

open Relr Relr.History Relr.Refinement

private def numbers (s : String) : IO (List Nat) := do
  if s.isEmpty then return []
  (s.splitOn ",").mapM fun field => do
    let some n := field.toNat? | throw (IO.userError s!"expected a number, got {field}")
    return n

private def records : List Nat → IO (List Record)
  | [] => pure []
  | site :: kind :: symbol :: addend :: rest => do
    return ⟨site, addend, kind == 8, symbol⟩ :: (← records rest)
  | _ => throw (IO.userError "truncated RELA record")

private def request (w : Nat) (op : String) (args payload : List Nat) :
    IO (Command × List Nat) := do
  let initial := fun seed p => (seed + p) % modulus w
  match op, args with
  | "layout", [slots, fit, seed] =>
    return (.layout payload (initial seed) slots (fit == 1), payload)
  | "patch", capacity :: removed =>
    let rs ← records payload
    let mapped := fun p => decide (0x4000 ≤ p ∧ p < 0x6000)
    return (.patch removed.contains rs mapped capacity, removed ++ rs.map Record.site)
  | "absent", [seed] => return (.absent (initial seed), [])
  | _, _ => throw (IO.userError s!"bad request {op} {args}")

private def report : Status → String
  | .published n => s!"published,{n}"
  | .retry n => s!"retry,{n}"
  | .unreadable => "unreadable"
  | .tooLarge => "tooLarge"
  | .unmapped => "unmapped"
  | .missingTable => "missingTable"
  | .unchanged => "unchanged"
  | .unsupported => "unsupported"
  | .invalid => "invalid"

private def history (input : IO.FS.Stream) (w : Nat) (big : Bool) (count : Nat) : IO Unit := do
  let mut current := empty (fun p => p % modulus w)
  let mut plan := Decisions.initialPlan current.image.words
  let mut fresh := freshInitial [] current.image.words
  let mut watched := [0]
  for i in [:count] do
    let line ← input.getLine
    let context := s!"width {w}, big endian {big}, operation {i+1}"
    let [op, args, payload, status, present, table, observations] := line.trimAscii.toString.splitOn "|"
      | throw (IO.userError s!"missing or malformed trace at {context}")
    let (cmd, touched) ← request w op (← numbers args) (← numbers payload)
    let (next, result) := attempt w big (production w) current cmd
    let (predicted, decision) := Decisions.predict w big plan cmd
    unless decision == result && predicted.present == next.present &&
        (Decisions.render w big predicted).image.table == next.image.table do
      throw (IO.userError s!"independent prediction disagrees with physical state at {context}")
    unless report result == status do
      throw (IO.userError s!"{context}: Rust reported {status}, Lean expected {report result}")
    unless present == (if next.present then "1" else "0") do
      throw (IO.userError s!"different table presence at {context}")
    unless next.image.table == (← numbers table) do
      throw (IO.userError s!"different published bytes at {context}")
    current := next
    plan := predicted
    fresh := observe w fresh cmd decision
    watched := canonical (watched ++ touched)
    -- The ELF loader visits every set bit, including after a padded placement.
    -- Probe retained, removed, newly routed and rejected fields on every step.
    let sites := readWire w big current.image.table
    let bias := 2^64 - 256
    let loaded := freshLoader w bias fresh
    for p in watched do
      unless plan.words p == current.image.words p && sites.count p == (if p ∈ plan.sites then 1 else 0) do
        throw (IO.userError s!"independent field prediction disagrees at {context}, site {p}")
    let expected := watched.flatMap fun p => [plan.words p, sites.count p, loaded p]
    unless expected == (← numbers observations) do
      throw (IO.userError s!"different addend, visit count or loaded word at {context}")

def main : IO Unit := do
  let input ← IO.getStdin
  let mut total := 0
  for w in [4,8] do
    for big in [false,true] do
      -- Eight placements per format. ELF64LE adds fourteen edge cases,
      -- every ordered pair of six requests with a reset, and twenty edits.
      let count := 8 + if w == 8 && !big then 14 + 3 * 6 * 6 + 20 else 0
      history input w big count
      total := total + count
  unless (← input.getLine).isEmpty do throw (IO.userError "unexpected trailing trace")
  IO.println s!"Checked {total} Rust RELR publication attempts against Lean"
