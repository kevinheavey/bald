import RelrOrderMirWire

/-! Compare the native stable sort and prefix with the standalone
contract. The driver reports the input and the bytes from Rela::encode. -/
open Relr Relr.RustOrder Relr.RustTables

private def numbers (s : String) : IO (List Nat) := do
  if s.isEmpty then return []
  (s.splitOn ",").mapM fun n => do
    let some v := n.toNat? | throw (IO.userError "invalid word")
    return v

private def fields : List Nat → IO (List Rela)
  | [] => pure []
  | p :: s :: k :: a :: xs => return ⟨p,s,k,signed a⟩ :: (← fields xs)
  | _ => throw (IO.userError "partial input row")

def main : IO Unit := do
  let stream ← IO.getStdin
  let mut cases := 0
  let mut rows := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let [kind, input, left, wire] := line.trimAscii.toString.splitOn "|"
      | throw (IO.userError "malformed native output")
    let some relative := kind.toNat? | throw (IO.userError "invalid relative type")
    let some split := left.toNat? | throw (IO.userError "invalid count")
    let xs ← fields (← numbers input)
    let some o := Mir.new reference relative xs | throw (IO.userError "search failed")
    let some run := Mir.prefixOf o | throw (IO.userError "bad prefix")
    let bs := serialize 8 false (← numbers wire)
    unless run.length == split && Mir.table o == bs && decode bs == some o.records do
      throw (IO.userError s!"order, count or encoding mismatch on case {cases}")
    cases := cases + 1
    rows := rows + xs.length
  unless cases == 535 do throw (IO.userError s!"expected 535 runs, got {cases}")
  IO.println s!"Checked {cases} Rust stable partitions with {rows} RELA rows"
