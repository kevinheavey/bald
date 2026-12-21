import LinkGuardDynamic
import LinkHistoryDynamicIO

/-! Use the installed libraries, never captured library copies. A fast
step only consumes input objects, options and the proposed operations. -/
open LinkGuardDynamic LinkHistoryDynamic
open System (FilePath)

private def command (v : Invocation) (role : Role) (tls : Bool) : IO Command := do
  unless tls do return .ordinary (← IO.ofExcept v.request) role
  let system := LinkHistoryTls.system v
  if !system.isEmpty then
    let some file := v.read LinkHistoryTls.loader | throw (IO.userError "missing TLS loader")
    let loader ← IO.ofExcept (Relr.Dynamic.Mixed.image ⟨file,0,none⟩)
    unless LinkHistoryTls.ExportsResolver loader do
      throw (IO.userError "missing versioned glibc resolver")
  return .tls (← IO.ofExcept (LinkHistoryTls.user v).request) role system

private def read (line : String) (tls : Bool) : IO Proposal := do
  let tag :: route :: root :: keys := line.trimAscii.toString.splitOn " "
    | throw (IO.userError "incomplete dynamic invocation")
  let some runtime := keys.mapM String.toNat? | throw (IO.userError "invalid runtime key")
  let dir := FilePath.mk root
  let (v,_) ← readInvocation dir runtime false
  let cmd ← command v (← readRole tag) tls
  let (k,p) ← LinkObjects.Observed.readProposal dir route (dir / "warm")
  return ⟨cmd,k,p⟩

def main (opts : List String) : IO Unit := do
  let (dir,tls) ← match opts with
    | [root] => pure (FilePath.mk root,false)
    | [root,"--tls"] => pure (FilePath.mk root,true)
    | _ => throw (IO.userError "usage: LinkGuardDynamicReplay DIRECTORY [--tls]")
  let stdin ← IO.getStdin
  let mut fs : LinkDelta.Dynamic.Files := fun _ => none
  let mut i := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let e ← read line tls
    let result := repair fs e
    match result with
    | .error msg => IO.println s!"refused {e.dst} {msg}"
    | .ok u =>
      IO.FS.withFile (dir / toString i) .writeNew fun f => f.write u.file
      match u.recovery with
      | none => IO.println s!"native {e.dst}"
      | some (why,p) => IO.println s!"sparse {e.dst} {p.writes.length} {why}"
    fs := next fs e result
    i := i + 1
