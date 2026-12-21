import LinkHistoryAudit

def main (args : List String) : IO Unit :=
  match args with
  | [] => auditHistory
  | ["--emit-dir",dir] => auditHistory (some dir)
  | ["--baseline",path] => do auditHistory none (some (← IO.FS.readBinFile path))
  | _ => throw (IO.userError "usage: LinkReplay [--emit-dir DIR | --baseline FILE]")
