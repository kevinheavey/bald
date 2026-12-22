import LinkReferenceStaticAudit
import LinkReferenceCommand

/-! The static linker and its checks under their former command line.
Tests use it until they move to LinkReferenceLinker. -/
open LinkReference LinkReference.Command

private def synopsis :=
  "usage: LinkReferenceMain ([--repair PREVIOUS] -o|--check|--audit|--audit-stripped) FILE [OPTION | INPUT]..."

def main (args : List String) : IO Unit := do
  let (prior,args) := match args with
    | "--repair"::previous::xs => (some previous,xs)
    | _ => (none,args)
  let mode :: name :: tail := args | throw (IO.userError synopsis)
  if prior.isSome && mode != "-o" then throw (IO.userError synopsis)
  let tail := tail.map fun a => if a == "--runtime" then "--eh-frame-hdr" else a
  let s ← IO.ofExcept (parse {flags.static := true, job.systemDirs := false} tail)
  match mode with
  | "-o" => do
    let p ← StaticLink.plan s.job
    warn p.warnings
    writeImage name (← (← IO.ofExcept p.target).write prior) true
  | "--check" => StaticAudit.check s.job name
  | "--audit" => StaticAudit.audit s.job name false
  | "--audit-stripped" => StaticAudit.audit s.job name true
  | _ => throw (IO.userError synopsis)
