import LinkProduction
import LinkSnapshot

open LinkObjects LinkInputs
open System (FilePath)

private def name (s : String) := if s == "-" then none else some s

private def probe (exe dir output : FilePath) (argv : List String) : IO Report := do
  IO.FS.createDir output
  let result ← IO.Process.output {
    cmd := exe.toString, args := argv.toArray, cwd := some dir,
    env := #[("INPUT_REPORT",some output.toString),("RAYON_NUM_THREADS",some "1")] }
  unless result.exitCode == 0 do throw (IO.userError s!"{dir}: {result.stderr}")
  let gc :: value :: script :: archive :: count :: paths := result.stdout.trimAscii.toString.splitOn " "
    | throw (IO.userError "missing input report")
  let some n := count.toNat? | throw (IO.userError "invalid member count")
  unless gc == "1" || gc == "0" do throw (IO.userError "invalid GC mode")
  let setting ← match name value with
    | none => pure none
    | some s => do
      let some val := s.toNat? | throw (IO.userError "invalid numeric assignment")
      pure (some val)
  unless (← output.readDir).size == paths.length + n do
    throw (IO.userError "wrong number of expanded files")
  let units ← (List.range (paths.length + n)).mapM fun j =>
    IO.FS.readBinFile (output / toString j)
  return ⟨paths,name archive,name script,
    ⟨units.take paths.length, units.drop paths.length, gc == "1", setting⟩⟩

private def reject (v : Invocation) (r : Report) : IO Unit := do
  match check v r with
  | .error "Rust input expansion differs from invocation" => return ()
  | _ => throw (IO.userError "expected input mismatch")

def main (args : List String) : IO Unit := do
  let [exe,root] := args | throw (IO.userError "expected probe and temporary directory")
  let stdin ← IO.getStdin
  let mut count := 0
  let mut units := 0
  let mut accepted := 0
  let mut archive := false
  let mut script := false
  let mut inline := false
  let mut collected := false
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let route :: out :: _ :: dir :: argv := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "missing invocation")
    let v ← snapshot dir argv
    let r ← probe exe dir (FilePath.mk root / toString count) argv
    if route == "rejected" then
      IO.ofExcept (check v r)
    else
      let path := FilePath.mk dir
      let notes := (← IO.FS.readFile (path / "dependencies")).splitOn " "
      let e : Production.Evidence := ⟨r,notes,← IO.FS.readBinFile (path / "cache"),
        ← IO.FS.readBinFile (path / "replace")⟩
      let a ← IO.ofExcept (Driver.check v (← IO.FS.readBinFile out))
      let _ ← IO.ofExcept (Production.check a e)
      if accepted == 0 then
        for bad in [{e with notes := []}, {e with cache := ByteArray.empty},
            {e with report := {r with regular := []}}] do
          if let .ok _ := Production.check a bad then
            throw (IO.userError "accepted incomplete production evidence")
      accepted := accepted + 1
    let i := r.source
    if count == 0 then
      -- Keep the original names and reorder just the bytes, then vice versa.
      reject v {r with source := {i with regular := i.regular.reverse}}
      reject v {r with regular := r.regular.reverse}
      let first :: rest := i.regular | throw (IO.userError "no regular objects")
      reject v {r with source := {i with regular := rest}}
      let changed := first.set! (first.size - 1) (first.get! (first.size - 1) ^^^ 1)
      reject v {r with source := {i with regular := changed :: rest}}
    if i.gc && !collected then
      reject v {r with source := {i with gc := false}}
      collected := true
    if !i.archive.isEmpty && !archive then
      reject v {r with source := {i with archive := i.archive.reverse}}
      reject v {r with archive := none}
      archive := true
    if let some n := i.setting then
      if r.script.isSome && !script then
        reject v {r with script := none}
        reject v {r with source := {i with setting := some (n+1)}}
        script := true
      if r.script.isNone && !inline then
        reject v {r with source := {i with setting := none}}
        inline := true
    units := units + i.regular.length + i.archive.length
    count := count + 1
  unless archive && script && inline && collected do
    throw (IO.userError "missing input controls")
  unless accepted > 0 do throw (IO.userError "no approved output")
  IO.println s!"Joined {accepted} approved images to production input, dependency and placement records."
  IO.println s!"Matched {units} Rust input units across {count} commands, rejected ten report mutations."
