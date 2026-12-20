import IndexedList
import DynMirOutput
open Relr.Dynamic MirExec

private def list (s : String) : IO (List Nat) := do
  if s == "-" then return []
  (s.splitOn ",").mapM fun item => do
    let some n := item.toNat? | throw (IO.userError "invalid DSO index")
    pure n

private def mutations (text : String) (sig : String) : IO Nat := do
  let some rows := Rust.extract text sig | throw (IO.userError sig)
  let mut changed := 0
  for row in rows do
    let last::prev := row.reverse | throw (IO.userError "empty block")
    let some (call,_) := Rust.exit? last | throw (IO.userError "bad edge")
    for line in prev.reverse ++ call.toList do
      let (shape,regs) := lex line
      let some cmd := parse line | throw (IO.userError line)
      for (i,_) in regs.indexed do
        let altered := regs.set i 901
        let fields := shape.splitOn "_#"
        let some head := fields.head? | throw (IO.userError shape)
        let edit := (altered.zip fields.tail).foldl (fun s p => s ++ "_" ++ toString p.1 ++ p.2) head
        unless parse edit == some (cmd.1,altered) && parse edit != some cmd do
          throw (IO.userError s!"unobserved register in {line}")
        changed := changed+1
  return changed

def main (args : List String) : IO Unit := do
  let [file,trace] := args | throw (IO.userError "MIR and probe paths required")
  let text ← IO.FS.readFile file
  unless validate text do throw (IO.userError "unrecognized MIR program")
  let changes ← [Rust.RetainOp.body.signature,Rust.PriorOp.body.signature].mapM (mutations text)
  let lines := (← IO.FS.readFile trace).trimAscii.toString.splitOn "\n"
  let mut failed := 0
  for line in lines do
    let [count,mask,keys,out] := line.splitOn " " | throw (IO.userError line)
    let some n := count.toNat? | throw (IO.userError count)
    let ids ← list keys
    let uses ← list mask
    let expected ← if out == "panic" then pure none else some <$> list out
    let result := run retain prior n uses.contains ids
    unless result == expected do throw (IO.userError s!"{line} got {result}")
    if result.isNone then failed := failed+1
  unless failed > 0 && failed < lines.length do throw (IO.userError "missing controls")
  IO.println s!"MIR registers: {(changes.foldl Nat.add 0)} operand edits distinguished, {lines.length} Rust executions including {failed} short-slice failures"
