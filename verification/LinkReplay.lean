import LinkHistoryAudit

def main (args : List String) : IO Unit :=
  match args with
  | [] => auditHistory
  | ["--emit-dir",dir] => auditHistory (some dir)
  | _ => throw (IO.userError "usage: LinkReplay [--emit-dir DIR]")
