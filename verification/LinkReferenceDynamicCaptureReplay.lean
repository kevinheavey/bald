import LinkReferenceDynamicCaptureGraph
import Lean.Data.Json

open Relr.Dynamic LinkReference.Dynamic.Publication.Capture Lean

private structure Manifest where
  argv : List String
  files : List String
  reference : Option String
  deriving FromJson

private def read (m : Manifest) : IO Step := do
  let _::_::_::"-o"::name::_ := m.argv | throw (IO.userError "expected output argument")
  unless Invocation.leaf name && m.files.all Invocation.leaf && m.reference.all Invocation.leaf do
    throw (IO.userError "invalid capture path")
  let files ← m.files.mapM fun (f : String) => do pure (f,← IO.FS.readBinFile f)
  return ⟨⟨m.argv,files⟩,name,← IO.FS.readBinFile name⟩

def main (args : List String) : IO Unit := do
  let [mir,path] := args | throw (IO.userError "expected retention MIR and graph manifest")
  let text ← IO.FS.readFile mir
  unless MirExec.validate text do throw (IO.userError "retention MIR differs")
  let inputs : List Manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  unless !inputs.isEmpty do throw (IO.userError "no captured commands")
  let steps ← inputs.mapM read
  let ⟨outputs,_⟩ ← IO.ofExcept (run text steps)
  for cmd in inputs, pair in outputs.reverse do
    if let some file := cmd.reference then
      unless (← IO.FS.readBinFile file) == pair.reference do
        throw (IO.userError s!"{pair.name}: standalone reference differs")
  let n := outputs.foldl (fun n a => n+a.uses) 0
  let publications := if outputs.length == 1 then "publication" else "publications"
  let occurrences := if n == 1 then "occurrence" else "occurrences"
  IO.println s!"Checked {outputs.length} {publications} and {n} original relocation {occurrences}"
