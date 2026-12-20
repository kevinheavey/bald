import RelrStore

/-!
A cross-check of the physical store. The requests describe the input
queue before empty writes are dropped. No Rust classification, chunk
offset, completion order or byte is used to seed the Lean execution.
-/

open Relr.Store

private def numbers (s : String) : IO (List Nat) := do
  if s.isEmpty then return []
  (s.splitOn ",").mapM fun field => do
    let some n := field.toNat? | throw (IO.userError s!"bad number {field}")
    return n

private def requests (s : String) : IO (List Fill) := do
  if s.isEmpty then return []
  (s.splitOn ";").mapM fun field => do
    let [o, len, seed] ← numbers field | throw (IO.userError "expected offset, length and byte")
    unless seed < 256 do throw (IO.userError "invalid byte")
    return ⟨o, len, seed⟩

private def runs (s : String) : IO (List (Nat × Nat)) := do
  (s.splitOn ";").mapM fun field => do
    let [len, b] ← numbers field | throw (IO.userError "expected run length and byte")
    return (len, b)

private def varying (a : Fill) : Write :=
  ⟨a.offset, (List.range a.len).map fun i => (a.byte + i * 37) % 256⟩

private def checkSmall (size : Nat) (as : List Fill) (status bytes : String) : IO Unit := do
  unless size ≤ 24 && as.all (fun a => decide (a.len ≤ 24)) do
    throw (IO.userError "expected a small serial case")
  let ws := as.map varying
  let initial := fun _ : Nat => 165
  -- All nonempty ranges must fit before the first copy (staged_replay).
  let (f, ok) := staged initial (replay size (2 ^ 21) initial ws)
  unless status == (if ok then "1" else "0") do
    throw (IO.userError "different outcome of checked copy")
  let got ← numbers bytes
  unless read f 0 size == got do throw (IO.userError "different physical file")
  if ok then
    -- Also compare with a serial replay in the original request order.
    unless read (queue initial ws) 0 size == got do
      throw (IO.userError "reordering changed the final bytes")

private def checkLarge (size : Nat) (as : List Fill) (status bytes : String) : IO Unit := do
  unless size ≥ 2 ^ 22 && as.all (fun a => decide (a.offset + a.len ≤ size)) do
    throw (IO.userError "expected an in-bounds large case")
  -- parallel_certificate checks every output byte in any completion order.
  unless status == "1" && certifies 165 as size 0 (← runs bytes) do
    throw (IO.userError "bad parallel store certificate")

def main : IO Unit := do
  let input ← IO.getStdin
  let small := 720 + 9 * 9 * 4 * 4 + 4
  let large := 5
  let mut total := 0
  let mut failures := 0
  for i in [:small + large] do
    let line ← input.getLine
    let [length, raw, status, bytes] := line.trimAscii.toString.splitOn "|"
      | throw (IO.userError s!"missing or malformed queue {i+1}")
    let some size := length.toNat? | throw (IO.userError "bad file size")
    let as := (← requests raw).filter (fun a => a.len != 0)
    try
      if i < small then checkSmall size as status bytes
      else checkLarge size as status bytes
    catch e =>
      throw (IO.userError s!"queue {i+1}: {e}")
    total := total + size
    if status == "0" then failures := failures + 1
  unless (← input.getLine).isEmpty do throw (IO.userError "unexpected trailing queue")
  IO.println s!"Checked {small + large} Rust write queues ({total} bytes, {failures} failed stores)"
