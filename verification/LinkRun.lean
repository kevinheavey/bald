import LinkByteScan
import LinkDriver
import LinkSnapshot

/-!
Linux exercise for the guarded static driver. The only public file is
ROOT/out. The producer sees a private working directory and a fixed
output basename. Both attempts consume the same in-memory snapshot.
-/
open LinkObjects LinkObjects.Driver Relr.Elf
open System (FilePath)

private def produce (linker : String) (dir : FilePath) (v : Invocation)
    (warm : Bool) : IO (ResultOf ByteArray) := do
  try
    let cmd ← IO.ofExcept (LinkConfig.parse v.args)
    for name in cmd.names.eraseDups do
      let data ← IO.ofExcept (v.file name)
      let path := dir / name
      let same ← if ← path.pathExists then do
        pure (LinkByteScan.sameBytes (← IO.FS.readBinFile path) data)
      else pure false
      unless same do
        IO.FS.writeBinFile path data
    let out := dir / "out"
    if !warm && (← out.pathExists) then IO.FS.removeFile out
    let args := if warm then v.args else v.args.replace "--incremental" "--no-incremental"
    let result ← IO.Process.output {
      cmd := linker, args := args.toArray, cwd := some dir
      env := #[("BALD_CACHE",some (if warm then "cache" else "0")),
        ("BALD_INTERNAL_REPLACE_SPACING",some "0"),("DEBUGINFOD_URLS",some "")] }
    if result.exitCode != 0 then return .error s!"linker exited {result.exitCode}: {result.stderr}"
    return .ok (← IO.FS.readBinFile out)
  catch e => return .error e.toString

-- Write the checked bytes, never rename the producer's mutable file.
private def publish {v : Invocation} (root : FilePath) (a : Approval v) : IO Unit := do
  let temp := root / "next"
  IO.FS.writeBinFile temp a.file
  IO.setAccessRights temp {user := {read := true, write := true, execution := true}}
  unless LinkByteScan.sameBytes (← IO.FS.readBinFile temp) a.file do
    throw (IO.userError "staged bytes changed")
  IO.FS.rename temp (root / "out")

private def revision (linker : String) (root : FilePath) (line : String) : IO Route := do
  let dir :: args := line.trimAscii.toString.splitOn " " | throw (IO.userError "missing snapshot")
  let v ← snapshot dir args
  -- Reject unsupported script syntax before invoking either producer.
  let cmd ← IO.ofExcept (LinkConfig.parse args)
  let _ ← IO.ofExcept (v.inputs cmd)
  let warm ← produce linker (root / "warm") v true
  let result ← choose v warm (produce linker (root / "fresh") v false)
  let (route,a) ← IO.ofExcept result
  publish root a
  return route

def main (args : List String) : IO Unit := do
  let [linker,dir] := args | throw (IO.userError "expected absolute ld.lld path and new session directory")
  unless (FilePath.mk linker).isAbsolute do throw (IO.userError "expected absolute linker path")
  let root := FilePath.mk dir
  IO.FS.createDir root
  IO.FS.createDir (root / "warm")
  IO.FS.createDir (root / "fresh")
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let status ← try
      let route ← revision linker root line
      pure (if route == .warm then "warm" else "fresh")
    catch e =>
      IO.eprintln e
      pure "preserved"
    output.putStrLn status
    output.flush
