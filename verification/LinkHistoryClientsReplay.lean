import LinkHistoryPlannedIO

/-! Replay the recorded links of a project. Programs that are installed already have to work with each new library,
except with `--alone`. -/
open LinkHistoryClients LinkHistoryClients.Planned

def main : List String → IO Unit
  | [] => Replay.play interface
  | ["--alone"] => Replay.play interface true
  | _ => throw (IO.userError "expected no arguments or --alone")
