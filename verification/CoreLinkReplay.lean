import CoreLinkArchive

/-! Run parts of the shared core by themselves, to compare them with
the tools that define their formats. -/
open CoreLink

/-- Print each member's header position, name bytes and path, and copy its
contents to a numbered file. -/
private def archive (path out : String) : IO Unit := do
  let members ← Archive.load path (← IO.FS.readBinFile path)
  for i in [:members.size] do
    let m := members[i]!
    IO.FS.writeBinFile s!"{out}/{i}" m.data
    IO.println s!"{m.offset}\t{" ".intercalate ((letters m.name).map toString)}\t{m.path}"

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["archive",path,out] => archive path out
    | _ => throw (IO.userError "expected: archive FILE OUTPUT-DIRECTORY")
    return 0
  catch e =>
    IO.eprintln s!"core-link: {e}"
    return 1
