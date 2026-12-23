import LinkGuardDynamic
import LinkHistoryPlannedIO

/-! Use the installed libraries, never captured library copies. A fast
step only consumes input objects, options and the proposed operations. -/
open LinkGuardDynamic LinkHistoryDynamic LinkHistoryClients LinkHistoryClients.Planned
open System (FilePath)

private def read (line : String) : IO (Change Source) := do
  let tag :: route :: root :: keys := line.trimAscii.toString.splitOn " "
    | throw (IO.userError "incomplete dynamic invocation")
  let some runtime := keys.mapM String.toNat? | throw (IO.userError "invalid runtime key")
  let dir := FilePath.mk root
  let (v,log) ← readInvocation dir runtime false
  let entry := fun (dst : Nat) => do return Entry.mk dst (← IO.ofExcept (Role.read tag)) (Role.hosted tag) v [] route log
  let q ← IO.ofExcept (← entry 0).user.request
  let e ← entry q.dst
  for s in e.system do
    let some b := v.read s | throw (IO.userError "missing service")
    let _ ← IO.ofExcept (service s b)
  let (k,p) ← LinkObjects.Observed.readProposal dir route (dir / "warm")
  return ⟨e.client q,k,p⟩

def main : List String → IO Unit
  | [root] => do
    let dir := FilePath.mk root
    let stdin ← IO.getStdin
    let mut fs : LinkDelta.Planned.Files := fun _ => none
    let mut i := 0
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      let e ← read line
      let result := repair policy fs e
      match result with
      | .error msg => IO.println s!"refused {e.recipe.dst} {msg}"
      | .ok u =>
        IO.FS.withFile (dir / toString i) .writeNew fun f => f.write u.file
        match u.recovery with
        | none => IO.println s!"native {e.recipe.dst}"
        | some (why,p) => IO.println s!"sparse {e.recipe.dst} {p.writes.length} {why}"
      fs := next fs e result
      i := i + 1
  | _ => throw (IO.userError "usage: LinkGuardDynamicReplay DIRECTORY")
