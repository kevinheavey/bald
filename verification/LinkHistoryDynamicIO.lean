import LinkHistoryDynamicDriver
import LinkHistoryPlanIO

open LinkHistoryDynamic
open System (FilePath)

/-- Read a recorded command with its files. `providers` says whether to read the shared objects of the project too. -/
def LinkHistoryDynamic.readInvocation (dir : FilePath) (runtime : List Nat) (providers : Bool) :
    IO (Invocation × List String) := do
  let text ← IO.FS.readFile (dir / "observed")
  unless text.endsWith "\n" do throw (IO.userError "truncated dynamic observation")
  let log := (text.splitOn "\n").dropLast
  let some argv := log.head? | throw (IO.userError "missing argv")
  let "argv" :: args := argv.splitOn " " | throw (IO.userError "missing argv")
  let files ← (← (dir / "inputs").readDir).toList.filterMapM fun entry => do
    if !providers && (keyOf entry.fileName).toOption.isSome then return none
    return some (entry.fileName,← IO.FS.readBinFile entry.path)
  return (⟨args,fun path => files.lookup path,runtime⟩,log)
