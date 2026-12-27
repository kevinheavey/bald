import DriverDsoCallerExtract

open DriverDsoCaller.Mir in
def main (args : List String) : IO Unit := do
  let [mode,file,policyFile] := args | throw (IO.userError "expected MODE PATH.mir POLICY.mir")
  let policy ← IO.FS.readFile policyFile
  unless policyMatches policy do throw (IO.userError "unexpected production policy")
  for (a,b) in policyChanges do
    if policyMatches (policy.replace a b) then throw (IO.userError s!"policy mutation missed: {a}")
  let src ← IO.FS.readFile file
  let checks := mode == "true"
  unless (checks || mode == "false") && project checks src && !project (!checks) src do
    throw (IO.userError "unexpected collect_dso_definitions MIR")
  let mutant := src.replace "_4 = Le(move _5, move _6)" "_4 = Lt(move _5, move _6)"
  unless visitor mutant == some strict do
    throw (IO.userError "strict comparison did not decode")
  for (a,b) in changes do
    let bad := src.replace a b
    if bad == src || project checks bad then throw (IO.userError s!"mutation missed: {a}")
  IO.println s!"collect_dso_definitions {mode}: caller, probe, visit, chunk. Rejected {changes.length} caller + {policyChanges.length} policy changes and opposite mode."
