import CliInfo

open CliInfo

private def reply : Notice → String
  | .help => "help"
  | .version => "version"

private def arity : CliGroups.Arity := fun w _ => if w == "-l" || w == "-o" then 1 else 0

private def decideAction (lld : Bool) (ws : List String) : String :=
  let heads := (CliGroups.split arity ws).options.map (·.head)
  let before := heads.takeWhile (· != "--bad-info-option")
  match expected lld {} (before.map flag) with
  | .inl now => reply now
  | .inr s =>
    if before.length != heads.length then
      if lld then "unknown argument: --bad-info-option" else "unknown flag: --bad-info-option"
    else
      match s.long with
      | some later => reply later
      | none =>
        let inputs := heads.filterMap fun w =>
          if w == "entry.o" then some true else if w == "-l" then some false else none
        match banner s.short false lld inputs with
        | .stop => "version"
        | .proceed => "banner"
        | .silent => if inputs.isEmpty then "no input files" else "continue"
        | .stderr => "unexpected ld64 syntax"

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let driver :: ws := (line.dropEnd 1).toString.splitOn "\t"
      | throw (IO.userError "missing driver")
    IO.println (decideAction (driver == "ld.lld") ws)
