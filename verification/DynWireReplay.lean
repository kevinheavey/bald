import DynWire

open Relr Relr.Dynamic.Wire

private def checkLine (line : String) : Option Bool := do
  let name :: site :: info :: add :: status :: next :: bytes := line.splitOn " " | none
  let some a := all.find? (fun a => ((reprStr a).splitOn ".").getLast! == name) | none
  let r : Record := ⟨← site.toNat?,← info.toNat?,← add.toInt?⟩
  let output := run a 32 3 [r]
  let code := match output.error with
    | none => 0
    | some .symbol => 1
    | some .kind => 2
    | some .offset => 3
    | some .addend => 4
    | _ => 5
  let mem := Store.queue (fun _ => 165) (Dynamic.Writer.stores output.ops)
  return code == (← status.toNat?) && output.next == (← next.toNat?) &&
    Store.read mem 0 32 == (← bytes.mapM String.toNat?)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected record trace")
  let lines := (← IO.FS.readFile path).trimAscii.toString.splitOn "\n"
  unless lines.length == 21*7*9 do throw (IO.userError "missing wire replay cases")
  for line in lines do
    unless checkLine line == some true do throw (IO.userError s!"production mismatch {line}")
  IO.println s!"Checked {lines.length} physical ELF records and range errors from Rust"
