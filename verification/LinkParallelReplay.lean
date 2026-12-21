import LinkPatchSchedule

/-- Run before reading the result of the observed command. -/
def main (args : List String) : IO Unit := do
  let [previous,before,program,published] := args
    | throw (IO.userError "usage: LinkParallelReplay PREVIOUS BEFORE PLAN PUBLISHED")
  let old ← IO.FS.readBinFile previous
  unless old.data == (← IO.FS.readBinFile before).data do
    throw (IO.userError "wrong in-place predecessor")
  let file ← IO.ofExcept (LinkPatch.Parallel.run old (← IO.FS.readBinFile program))
  unless file.data == (← IO.FS.readBinFile published).data do
    throw (IO.userError "parallel publication differs")
