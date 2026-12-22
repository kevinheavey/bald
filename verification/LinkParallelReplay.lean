import LinkPatchQueue
open LinkPatch

def branch (ops : List Copy) : List String → IO Unit
  | [] => pure ()
  | [count,used] => do
    let some n := count.toNat? | throw (IO.userError "invalid worker count")
    let predicted := Partition.eligible true n true ops
    unless used == toString predicted do throw (IO.userError "different parallel decision")
    unless Partition.neighbors (Partition.arrange ops) do
      throw (IO.userError "overlapping worker slices")
  | _ => throw (IO.userError "expected THREADS USED")

/-- Run before reading the result of the observed command. -/
def main (args : List String) : IO Unit := do
  let previous :: before :: program :: published :: mode := args
    | throw (IO.userError "usage: LinkParallelReplay PREVIOUS BEFORE PLAN PUBLISHED [THREADS USED [FORECAST]]")
  let old ← IO.FS.readBinFile previous
  unless old.data == (← IO.FS.readBinFile before).data do
    throw (IO.userError "wrong in-place predecessor")
  let data ← IO.FS.readBinFile program
  match mode with
  | [] => pure ()
  | [count,used,forecast] =>
    IO.ofExcept (Queue.compare old.size (← IO.FS.readBinFile forecast) data)
    branch (← IO.ofExcept (readPlan data old.size)) [count,used]
  | _ => branch (← IO.ofExcept (readPlan data old.size)) mode
  let file ← IO.ofExcept (Parallel.run old data)
  unless file.data == (← IO.FS.readBinFile published).data do
    throw (IO.userError "parallel publication differs")
