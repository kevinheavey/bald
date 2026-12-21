import LinkGuard
import LinkHistoryPlanIO
import LinkSnapshot

/-! Replay untrusted, well-framed proposals without an output oracle.
A fast command does not open the post-link or fresh executable. -/
open LinkObjects LinkGuard
open LinkObjects.Observed (Kind)
open System (FilePath)

private def kind : String → IO Kind
  | "full" => pure .cold
  | "retry" => pure .retry
  | "null" => pure .nullHit
  | "patch" => pure .patch
  | "replace" => pure .replace
  | "rejected" => pure .reject
  | _ => throw (IO.userError "unknown route")

private def read (line : String) : IO Edit := do
  let route :: path :: _ :: root :: args := line.trimAscii.toString.splitOn " "
    | throw (IO.userError "incomplete invocation")
  let dir := FilePath.mk root
  let r ← IO.ofExcept (LinkHistoryReference.request (← snapshot dir args))
  let k ← kind route
  let expanded ← if k == .cold || k == .retry then IO.FS.readBinFile path else pure ByteArray.empty
  let p ← Observed.readPlan dir route expanded
  return ⟨{request := r},k,p.getD .unchanged⟩

def main (opts : List String) : IO Unit := do
  let (dir,prior) ← match opts with
    | [root] => pure (FilePath.mk root,none)
    | [root,"--baseline",file] => pure (FilePath.mk root,some (← IO.FS.readBinFile file))
    | _ => throw (IO.userError "usage: LinkGuardReplay DIRECTORY [--baseline FILE]")
  let stdin ← IO.getStdin
  let mut s : LinkGuard.State := ⟨prior,{}⟩
  let mut i := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let e ← read line
    let result := repair s e
    match result with
    | .error msg => IO.println s!"refused {msg}"
    | .ok u =>
      IO.FS.withFile (dir / toString i) .writeNew fun f => f.write u.file
      match u.writer with
      | .native => IO.println "native"
      | .sparse why p => IO.println s!"sparse {p.writes.length} {why}"
    s := advance s result
    i := i + 1
