import LinkReferenceSystemGraph
import Lean.Data.Json

/-! Check the recorded links of a program and its libraries. The manifest lists the commands, providers first,
each with the files that it reads and that no earlier command makes. The outputs lie next to the manifest. -/
open Lean LinkReference.System.Graph

private structure Manifest where
  argv : List String
  files : List String
  deriving FromJson

private def outputOf : List String → Option String
  | "-o"::name::_ => some name
  | _::rest => outputOf rest
  | [] => none

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: LinkReferenceSystemGraphMain MANIFEST"; return 1
  try
    let commands : List Manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
    if commands.isEmpty then throw (IO.userError "no commands")
    let place := ((System.FilePath.mk path).parent.getD ".")
    let names := (commands.flatMap (·.files)).eraseDups
    let stored ← names.mapM fun (n : String) => do return (n,← IO.FS.readBinFile (place/n))
    let steps ← commands.mapM fun m => do
      let some output := outputOf m.argv | throw (IO.userError "expected an output")
      if names.contains output then throw (IO.userError s!"{output} has to come from its own command")
      return (⟨m.argv,output,← IO.FS.readBinFile (place/output)⟩ : Step)
    let base : CoreLink.Files := {read := fun p => stored.lookup p}
    let ⟨outputs,_⟩ ← IO.ofExcept (run base steps)
    IO.println s!"Compared {outputs.length} links, whose inputs ask the loader for {(outputs.map Pair.uses).sum} relocations."
    return 0
  catch e =>
    IO.eprintln s!"link-reference: {e}"
    return 1
