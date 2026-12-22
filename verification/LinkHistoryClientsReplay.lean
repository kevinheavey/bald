import LinkHistoryClientsIO
import LinkHistoryClientsDriver
import LinkHistoryStartup
import LinkReferenceDynamicChainHandoff

/-! The glibc and raw-entry policies share the same incremental
publication protocol, snapshots, refusal and withholding controls. -/
open LinkHistoryClients LinkHistoryClients.Elf LinkHistoryClients.Replay
open LinkDelta.Dynamic (Request readLibraryAt)
open LinkReference.Dynamic.Compare.Chain (Event Phase updates)
open LinkReference.Dynamic.Compare.Chain.Startup (before)

private def mode : String → Except String Mode
  | "functions" => pure .functions
  | "library" => pure .library
  | "language" => pure .language
  | "startup" => pure .startup
  | _ => throw "expected a client mode"

private def glibc : Interface Source where
  policy := policy
  parse s c := do
    let e : Entry := ⟨c.dst,← mode c.tag,c.command,c.raw,c.route,c.log⟩
    let d ← parse s.files e
    return ⟨e.client d.request,d.kind,fun prev after => do
      let _ ← refusal (s := s) d prev after
      return ()⟩

private def enter : Phase → Bool
  | .enter _ => true
  | .leave => false

/-- Emit the actual inferred status, callback counts and writes only after staging.
Neither a status nor callback names are inputs to the policy. -/
private def report (s : Directory Request) : IO Unit := do
  for r in s.live do
    if pie : r.job.interp.isSome then
      let a ← IO.ofExcept (readLibraryAt s.files.reference r.dst)
      let b ← IO.ofExcept (readLibraryAt s.files.native r.dst)
      let cert ← IO.ofExcept (LinkHistoryStartup.check r.job s.files a b)
      let x := cert.application pie
      let calls := (x.trace.filterMap Event.phase).countP enter
      let pre := updates (before x.trace)
      let aliases := pre.countP (fun e => e.names.length > 1)
      let values := x.trace.filterMap fun ev => match ev with
        | .store _ _ _ _ v _ => some (toString v)
        | _ => none
      IO.println (s!"PIE {r.dst} {x.status} {calls} {pre.length} {aliases} " ++
        s!"{(updates x.trace).length} " ++ String.intercalate " " values)

private def raw : Interface Request where
  policy := LinkHistoryStartup.policy
  parse s c := do
    let d ← LinkHistoryDynamic.identify s.files c.command c.raw c.route c.log
    let r := LinkHistoryStartup.recipe d.request
    unless c.tag == (if d.request.interp.isSome then "raw" else "scope") do
      throw "different client mode"
    if r.dst ∈ r.keys then throw "destination also used as input"
    return ⟨r,d.kind,fun prev after => do
      let _ ← LinkHistoryDynamic.verify s.files
        ⟨d.request,.scope,d.kind,LinkHistoryDynamic.events d.kind,.refused prev after⟩
      return ()⟩
  report := report

def main : List String → IO Unit
  | [] => play glibc
  | ["--raw"] => play raw
  | _ => throw (IO.userError "expected no arguments or --raw")
