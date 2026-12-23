import LinkReferenceUnfold
import SystemLinkRun

/-! Run a freestanding program from another linker beside our own link of the same command,
and expect the same calls, loads, stores and exit status. Each has its own libraries. -/
namespace LinkReference.Command
open SystemLink.Compare

private def libraries (paths : List String) : IO (List Relr.Dynamic.Source) := do
  let files ← paths.mapM fun (p : String) => return Dynamic.InputFile.mk (← IO.FS.readBinFile p) (some (Dynamic.ascii p))
  return Dynamic.InputFile.place files []

/-- Our libraries come after `--with=`, and those of the other program after `--against=`. -/
def runBoth (status : Nat) (path : String) (args : List String) : IO Unit := do
  let named := fun (key : String) => args.filterMap fun a => (a.dropPrefix? key).map (·.toString)
  let own := named "--with="
  let other := named "--against="
  let s ← interpret (args.filter fun a => !a.startsWith "--with=" && !a.startsWith "--against=")
  let (x,_) ← System.plan s.job.unfolded
  let one ← IO.ofExcept x.emit
  let two ← IO.FS.readBinFile path
  let files ← libraries own
  let others ← libraries other
  for attempt in [:12] do
    match sameRun x one two files others ⟨s.job.folding,false⟩ status (Dynamic.Compare.Chain.budget attempt) with
    | .ok r =>
      IO.println s!"Both made {(r.twin.trace.filter Dynamic.Compare.Chain.Event.called).length} calls and stopped with status {status}."
      return
    | .error e => if e != Dynamic.Compare.Chain.exhausted then throw (IO.userError e)
  throw (IO.userError Dynamic.Compare.Chain.exhausted)

end LinkReference.Command

def main (args : List String) : IO UInt32 := do
  try
    let status::path::rest := args | throw (IO.userError "usage: SystemLinkRunMain STATUS FILE [--with=LIBRARY]... [--against=LIBRARY]... [LINKER ARGUMENT]...")
    let some status := status.toNat? | throw (IO.userError "expected an exit status")
    LinkReference.Command.runBoth status path rest
    return 0
  catch e =>
    IO.eprintln s!"link-reference: {e}"
    return 1
