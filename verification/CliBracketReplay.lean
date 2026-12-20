import CliBracketState
import CliGroups
import CliMode
import CliMultiple

open CliArchive

private def arity : CliGroups.Arity := fun w _ =>
  if ["-o", "-l", "-z"].contains w then 1 else 0

private def edge : String → Option Edge
  | "--start-group" | "-(" => some .startGroup
  | "--end-group" | "-)" => some .endGroup
  | "--start-lib" => some .startLib
  | "--end-lib" => some .endLib
  | _ => none

private def definitions (g : CliGroups.Group) : Option CliMultiple.Flag :=
  match g.head, g.values with
  | "--allow-multiple-definition", _ => some .allow
  | "--no-allow-multiple-definition", _ => some .deny
  | "-z", ["muldefs"] => some .muldefs
  | _, _ => none

private def mode : String → Option CliMode.Kind
  | "-r" => some .reloc
  | "-no-pie" => some .exe
  | _ => none

private def replay (lld : Bool) (ws : List String) : Except String String := do
  let parsed := CliGroups.split arity ws
  let heads := parsed.options.map (·.head)
  let defs := CliMultiple.allowed lld (parsed.options.filterMap definitions)
  let modes := CliMode.describe lld (heads.filterMap mode).reverse
  let reloc := CliMode.finish modes matches .ok .reloc
  let mut groups := initial lld
  let mut global := false
  let mut current := false
  let mut inputs := #[]
  for w in heads do
    if let some e := edge w then
      match advance groups e with
      | .error f => throw s!"{w}: {f.message}"
      | .ok next => groups := next
    else if w == "-static" || w == "-Bstatic" then
      global := global || (inputs.isEmpty && (w == "-static" || !lld))
      current := true
    else if w == "-Bdynamic" then current := false
    else if w == "-r" && !lld then current := true
    else if ["entry.o", "a.o", "-l"].contains w then
      inputs := inputs.push s!"{groups.operand}:{groups.lazyInput}:{reloc || current}"
  if lld && !parsed.rest.isEmpty then throw "unknown argument: --"
  if let some p := groups.scan.problem lld then throw p.message
  if inputs.isEmpty then throw "no input files"
  return s!"{defs} {global} {current} {groups.depth.getD 0} " ++ String.intercalate " " inputs.toList

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let driver :: ws := (line.dropEnd 1).toString.splitOn "\t"
      | throw (IO.userError "missing driver")
    match replay (driver == "ld.lld") ws with
    | .ok out => IO.println out
    | .error msg => IO.println ("error " ++ msg)
