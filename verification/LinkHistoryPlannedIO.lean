import LinkHistoryClientsIO
import LinkHistoryPlannedDriver
import LinkReferenceDynamicChainHandoff

/-! Roles in the records of a project, and what a comparison of its programs has found. -/
namespace LinkHistoryClients.Planned
open LinkReference.Dynamic.Compare.Chain (Event Phase updates)
open LinkReference.Dynamic.Compare.Chain.Startup (before)

def Role.read (tag : String) : Except String Role :=
  match tag with
  | "relay" => return .relay
  | "raw" => return .run {}
  | "scope" | "provider" | "consumer" | "scalars" | "pointers" | "functions" | "library" | "language" | "startup" => return .scope
  | _ => do
    let [label,value] := tag.splitOn "-" | throw "unknown dynamic role"
    let some n := value.toNat? | throw "invalid exit status"
    unless n < 256 do throw "invalid exit status"
    match label with
    | "exit" => return .run {status := some n}
    | "nested" => return .nested n
    | "read" => return .run {status := some n, reads := true}
    | "write" => return .run {status := some n, reads := true, writes := true}
    | _ => throw "unknown dynamic role"

/-- Links for programs with libc. -/
def Role.hosted (tag : String) : Bool := ["functions","library","language","startup"].contains tag

private def enter : Phase → Bool
  | .enter _ => true
  | .leave => false

/-- The status of each program that ran, its startup functions and what it stored, before the program itself started and in all. -/
def report (s : Directory Source) : IO Unit := do
  for r in s.live do
    let .run ask := r.job.role | continue
    let own := r.scope s.files.reference
    let l ← IO.ofExcept (inputs r own)
    let n ← IO.ofExcept (inputs r (r.scope s.files.native))
    let k ← IO.ofExcept (r.job.link own)
    let a ← IO.ofExcept (LinkDelta.Planned.readLibraryAt s.files.reference r.dst)
    let b ← IO.ofExcept (LinkDelta.Planned.readLibraryAt s.files.native r.dst)
    let e ← IO.ofExcept (execute k.image l n a b ask)
    let trace := e.run.twin.trace
    let calls := (trace.filterMap Event.phase).countP enter
    let pre := updates (before trace)
    let aliases := pre.countP (fun e => e.names.length > 1)
    let values := trace.filterMap fun ev => match ev with
      | .store _ _ _ _ v _ => some (toString v)
      | _ => none
    IO.println (s!"PIE {r.dst} {e.status} {calls} {pre.length} {aliases} " ++
      s!"{(updates trace).length} " ++ String.intercalate " " values)

def interface : Replay.Interface Source where
  policy := policy
  parse s c := do
    let e : Entry := ⟨c.dst,← Role.read c.tag,Role.hosted c.tag,c.command,c.raw,c.route,c.log⟩
    let d ← parse s.files e
    return ⟨e.client d.request,d.kind,fun prev after => do
      let _ ← refusal (s := s) d prev after
      return ()⟩
  report := report

end LinkHistoryClients.Planned
