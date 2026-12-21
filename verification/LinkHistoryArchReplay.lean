import LinkHistoryArchEdits

open LinkHistoryArch

private def sample (folder : String) : IO Sample := do
  let dir := System.FilePath.mk folder
  let read (name : String) := IO.FS.readBinFile (dir / name)
  let action ← match (← IO.FS.readFile (dir / "route")).trimAscii.toString with
    | "full" => pure Action.full
    | "null" => pure Action.hit
    | "patch" => do
      pure (Action.patch (← read "obs-patch-before") (← read "comparison") (← read "obs-patch-plan"))
    | _ => throw (IO.userError "unknown relaxed route")
  return ⟨← read "regions.o",[← read "main.o"],action,← read "app",← read "fresh"⟩

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "usage: LinkHistoryArchReplay EDIT_DIR ...")
  let _ ← IO.ofExcept (replay none (← args.mapM sample))
  pure ()
