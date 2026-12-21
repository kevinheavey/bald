import LinkGuardRuntime
import LinkHistoryNativeIO

/-! Replay proposals against the current command. Neither the post-link
file on a fast path nor any reference file is an input. Missing evidence
is a miss. The command snapshot itself must be readable. -/
open LinkGuardRuntime LinkObjects
open System (FilePath)

private def read (dir : FilePath) (v : Invocation) (route : String) (path : FilePath) :
    IO (Option Proposal) := do
  if route == "rejected" then return none
  try
    let cmd ← IO.ofExcept (LinkConfig.parse v.args)
    let src ← IO.ofExcept (v.inputs cmd)
    let report : LinkInputs.Report := ⟨cmd.regular,cmd.archive,cmd.script,src⟩
    let record ← LinkHistoryNative.readRecord dir route
    let (_,plan) ← Observed.readProposal dir route path
    let (notes,cache,side) ← LinkHistoryNative.readMetadata dir
    return some ⟨report,record,plan,notes,cache,side⟩
  catch _ => return none

private def write (path : FilePath) (b : ByteArray) :=
  IO.FS.withFile path .writeNew fun f => f.write b

def main (opts : List String) : IO Unit := do
  let [root] := opts | throw (IO.userError "usage: LinkGuardRuntimeReplay DIRECTORY")
  let stdin ← IO.getStdin
  let mut s : State := none
  let mut i := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let route :: path :: _ :: folder :: args := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "incomplete invocation")
    let v ← snapshot folder args
    let e : Edit := ⟨⟨v,[]⟩,← read folder v route path⟩
    let out := repair s e
    match out with
    | .error err => IO.println s!"refused {err}"
    | .ok u =>
      let dir := FilePath.mk root / toString i
      IO.FS.createDir dir
      write (dir / "out") u.file.bytes
      if let some (cache,side) := u.file.metadata then
        write (dir / "cache") cache
        write (dir / "replace") side
      match u.method with
      | .native k => IO.println s!"native {k.route}"
      | .sparse why p => IO.println s!"sparse {p.writes.length} {why}"
    s := advance s out
    i := i + 1
