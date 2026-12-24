import CoreLinkArchive
import CoreLinkCommand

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

/-- Print each argument that a command line means, as the numbers of its
characters. -/
private def expand (style : Command.Style) (args : List String) : IO Unit := do
  for arg in ← Command.expand style 16 args do IO.println (" ".intercalate ((letters arg).map toString))

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["archive",path,out] => archive path out
    | "gnu"::args => expand .gnu args
    | "llvm"::args => expand .llvm args
    | "windows"::args => expand .windows args
    | _ => throw (IO.userError "expected: archive FILE OUTPUT-DIRECTORY, or gnu, llvm or windows and arguments")
    return 0
  catch e =>
    IO.eprintln s!"core-link: {e}"
    return 1
