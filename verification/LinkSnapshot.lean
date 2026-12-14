import LinkInvocation

open LinkObjects

def LinkConfig.Command.names (cmd : LinkConfig.Command) :=
  cmd.regular ++ cmd.archive.toList ++ cmd.script.toList

def LinkObjects.snapshot (dir : System.FilePath) (args : List String) : IO Invocation := do
  let cmd ← IO.ofExcept (LinkConfig.parse args)
  let names := cmd.names
  let files ← names.eraseDups.mapM fun (name : String) => do
    return (name, ← IO.FS.readBinFile (dir / name))
  return ⟨args, fun name => match files.lookup name with
    | some b => .ok b
    | none => .error s!"missing {name}"⟩
