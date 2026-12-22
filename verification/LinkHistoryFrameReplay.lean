import LinkHistoryFrameEdits
import LinkHistoryPlanIO

open LinkHistoryFrames LinkObjects.Observed

private def sample (dir : System.FilePath) : IO Edit := do
  let read := fun (name : String) => IO.FS.readBinFile (dir / name)
  let desc := (← IO.FS.readFile (dir / "command")).trimAscii.toString.splitToList Char.isWhitespace
  let route :: mode :: files := desc | throw (IO.userError "missing frame command")
  let gc ← match mode with
    | "--gc-sections" => pure true
    | "--no-gc-sections" => pure false
    | _ => throw (IO.userError "unknown frame GC option")
  let r := Request.mk (← files.mapM read) gc
  let b ← read "app"
  let some plan ← readPlan dir route b | return .refused r b
  return .publish r (← readKind route) plan b (← read "sparse")

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "usage: LinkHistoryFrameReplay EDIT_DIR ...")
  let _ ← IO.ofExcept (replay none (← args.mapM fun path => sample ⟨path⟩))
  pure ()
